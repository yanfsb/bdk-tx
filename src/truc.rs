// SPDX-License-Identifier: MIT OR Apache-2.0

use core::borrow::Borrow;
use core::fmt;

use bitcoin::{
    opcodes::all::{
        OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY, OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_PUSHNUM_1,
        OP_PUSHNUM_16,
    },
    script::Instruction,
    transaction::Version,
    OutPoint, Script, Transaction, TxIn, TxOut,
};
use miniscript::bitcoin;

const TRUC_VERSION: Version = Version(3);
const MAX_VSIZE: u64 = 10_000;
const MAX_CHILD_VSIZE: u64 = 1_000;

/// Whether a transaction has an unconfirmed TRUC ancestor in the target mempool or package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TrucAncestry {
    /// No unconfirmed TRUC ancestor.
    NoUnconfirmedTrucAncestor,
    /// Spends an unconfirmed TRUC ancestor.
    HasUnconfirmedTrucAncestor,
    /// Ancestry is unknown.
    Unknown,
}

/// Error returned by [`check_truc_size`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TrucSizeError {
    /// Previous output not found.
    MissingPrevout(OutPoint),
    /// Missing or invalid redeem script or witness script.
    MissingSpendingScript(OutPoint),
    /// Transaction is between 1,001 and 10,000 vB and ancestry is unknown.
    UnknownAncestry {
        /// Sigop-adjusted virtual size (vB).
        vsize: u64,
    },
    /// Transaction exceeds the applicable TRUC size limit.
    SizeExceeded {
        /// Sigop-adjusted virtual size (vB).
        vsize: u64,
        /// Applicable limit (vB).
        limit: u64,
    },
}

impl fmt::Display for TrucSizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingPrevout(outpoint) => write!(f, "previous output not found: {outpoint}"),
            Self::MissingSpendingScript(outpoint) => {
                write!(
                    f,
                    "missing or invalid redeem script or witness script for {outpoint}"
                )
            }
            Self::UnknownAncestry { vsize } => {
                write!(
                    f,
                    "cannot check the TRUC size limit of a {vsize} vB transaction without ancestry"
                )
            }
            Self::SizeExceeded { vsize, limit } => {
                write!(f, "TRUC size limit exceeded: {vsize} vB > {limit} vB")
            }
        }
    }
}

impl core::error::Error for TrucSizeError {}

/// Checks the [BIP431] sigop-adjusted virtual size limits of a finalized transaction.
///
/// Version-3 transactions are limited to 10,000 vB, or 1,000 vB when `ancestry` indicates an
/// unconfirmed TRUC ancestor (see [`TrucAncestry`]). Non-v3 transactions are ignored.
///
/// `prevout` supplies the spent [`TxOut`] for each input, and `bytes_per_sigop` is the target
/// node's policy value ([`bitcoin::policy::DEFAULT_BYTES_PER_SIGOP`] is 20 in Bitcoin Core).
/// Pair with a weight cap during coin selection to stay within the weight budget.
///
/// Returns [`TrucSizeError`] if the limit is exceeded, a prevout or spending script is missing
/// or invalid, or `ancestry` is [`TrucAncestry::Unknown`] for a 1,001–10,000 vB transaction.
///
/// [BIP431]: https://github.com/bitcoin/bips/blob/master/bip-0431.mediawiki
pub fn check_truc_size<T, F>(
    tx: &Transaction,
    prevout: F,
    ancestry: TrucAncestry,
    bytes_per_sigop: u32,
) -> Result<(), TrucSizeError>
where
    T: Borrow<TxOut>,
    F: FnMut(OutPoint) -> Option<T>,
{
    if tx.version != TRUC_VERSION {
        return Ok(());
    }

    let adjusted_weight = sigop_cost(tx, prevout)?.saturating_mul(u64::from(bytes_per_sigop));
    let vsize = tx.weight().to_wu().max(adjusted_weight).div_ceil(4);

    match ancestry {
        TrucAncestry::NoUnconfirmedTrucAncestor => {
            if vsize > MAX_VSIZE {
                return Err(TrucSizeError::SizeExceeded {
                    vsize,
                    limit: MAX_VSIZE,
                });
            }
        }
        TrucAncestry::HasUnconfirmedTrucAncestor => {
            if vsize > MAX_CHILD_VSIZE {
                return Err(TrucSizeError::SizeExceeded {
                    vsize,
                    limit: MAX_CHILD_VSIZE,
                });
            }
        }
        TrucAncestry::Unknown => {
            if vsize > MAX_VSIZE {
                return Err(TrucSizeError::SizeExceeded {
                    vsize,
                    limit: MAX_VSIZE,
                });
            }
            if vsize > MAX_CHILD_VSIZE {
                return Err(TrucSizeError::UnknownAncestry { vsize });
            }
        }
    }

    Ok(())
}

fn sigop_cost<T, F>(tx: &Transaction, mut prevout: F) -> Result<u64, TrucSizeError>
where
    T: Borrow<TxOut>,
    F: FnMut(OutPoint) -> Option<T>,
{
    let legacy_count = tx
        .input
        .iter()
        .map(|input| input.script_sig.as_script())
        .chain(
            tx.output
                .iter()
                .map(|output| output.script_pubkey.as_script()),
        )
        .map(|script| script.count_sigops_legacy() as u64)
        .fold(0_u64, u64::saturating_add);

    let mut cost = legacy_count.saturating_mul(4);

    for input in &tx.input {
        let outpoint = input.previous_output;
        let prevout = prevout(outpoint).ok_or(TrucSizeError::MissingPrevout(outpoint))?;
        cost = cost.saturating_add(spend_sigop_cost(input, &prevout.borrow().script_pubkey)?);
    }

    Ok(cost)
}

fn spend_sigop_cost(input: &TxIn, script_pubkey: &Script) -> Result<u64, TrucSizeError> {
    let missing_script = TrucSizeError::MissingSpendingScript(input.previous_output);

    let (redeem_cost, witness_program) = if script_pubkey.is_p2sh() {
        if !input.script_sig.is_push_only() {
            return Err(missing_script);
        }
        let Some(Ok(Instruction::PushBytes(redeem))) = input.script_sig.instructions().last()
        else {
            return Err(missing_script);
        };
        let redeem = Script::from_bytes(redeem.as_bytes());
        (count_accurate_sigops(redeem).saturating_mul(4), redeem)
    } else {
        (0, script_pubkey)
    };

    let witness_cost = if witness_program.is_p2wpkh() {
        1
    } else if witness_program.is_p2wsh() {
        let script = input.witness.last().ok_or(missing_script)?;
        count_accurate_sigops(Script::from_bytes(script))
    } else {
        // Taproot and other witness versions do not contribute to BIP141 sigop cost.
        0
    };

    Ok(redeem_cost.saturating_add(witness_cost))
}

// rust-bitcoin 0.32.102 can reuse a small-integer opcode across an intervening sigop.
// Accurate counting uses only the opcode immediately preceding CHECKMULTISIG.
fn count_accurate_sigops(script: &Script) -> u64 {
    let mut count = 0_u64;
    let mut small_int = None;

    for instruction in script.instructions().map_while(Result::ok) {
        let Instruction::Op(opcode) = instruction else {
            small_int = None;
            continue;
        };
        count = count.saturating_add(match opcode {
            OP_CHECKSIG | OP_CHECKSIGVERIFY => 1,
            OP_CHECKMULTISIG | OP_CHECKMULTISIGVERIFY => small_int.unwrap_or(20),
            _ => 0,
        });
        let (first, last) = (OP_PUSHNUM_1.to_u8(), OP_PUSHNUM_16.to_u8());
        let opcode = opcode.to_u8();
        small_int = (first..=last)
            .contains(&opcode)
            .then(|| u64::from(opcode - first + 1));
    }

    count
}
