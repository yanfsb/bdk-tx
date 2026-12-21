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

#[cfg_attr(coverage_nightly, coverage(off))]
#[cfg(test)]
mod tests {
    use super::*;
    use alloc::borrow::Cow;
    use alloc::vec;
    use bitcoin::hashes::Hash;
    use bitcoin::opcodes::all::{OP_NOP, OP_PUSHBYTES_0, OP_PUSHNUM_2, OP_PUSHNUM_NEG1};
    use bitcoin::policy::DEFAULT_BYTES_PER_SIGOP;
    use bitcoin::script::{Builder, PushBytesBuf};
    use bitcoin::{absolute, Amount, PubkeyHash, ScriptBuf, Txid, WPubkeyHash, Witness};

    fn spend() -> (Transaction, TxOut) {
        let prevout = TxOut {
            value: Amount::from_sat(100_000),
            script_pubkey: ScriptBuf::new_p2wpkh(&WPubkeyHash::all_zeros()),
        };
        let tx = Transaction {
            version: Version(3),
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::new(Txid::all_zeros(), 0),
                witness: Witness::from_slice(&[&[0_u8; 72][..], &[0_u8; 33][..]]),
                ..Default::default()
            }],
            output: vec![TxOut {
                value: Amount::from_sat(50_000),
                script_pubkey: prevout.script_pubkey.clone(),
            }],
        };

        (tx, prevout)
    }

    fn spend_at_vsize(vsize: usize) -> (Transaction, TxOut) {
        let (mut tx, prevout) = spend();
        // Only the serialized length matters here. The script has a three-byte
        // CompactSize prefix at every tested boundary.
        tx.output[0].script_pubkey = ScriptBuf::from_bytes(vec![0; vsize - 90]);
        assert_eq!(tx.vsize(), vsize);
        (tx, prevout)
    }

    fn push_script(script: &Script) -> PushBytesBuf {
        PushBytesBuf::try_from(script.as_bytes().to_vec()).unwrap()
    }

    fn p2sh_script_sig(script: &Script) -> ScriptBuf {
        Builder::new().push_slice(push_script(script)).into_script()
    }

    #[test]
    fn non_v3_skips_prevouts() {
        let (mut tx, _) = spend();
        for version in [Version::ONE, Version::TWO, Version(4)] {
            tx.version = version;
            assert_eq!(
                check_truc_size::<&TxOut, _>(
                    &tx,
                    |_| panic!("unexpected prevout lookup"),
                    TrucAncestry::Unknown,
                    DEFAULT_BYTES_PER_SIGOP
                ),
                Ok(())
            );
        }
    }

    #[test]
    fn truc_size_boundaries() {
        let cases = [
            (
                TrucAncestry::NoUnconfirmedTrucAncestor,
                10_000_usize,
                &[9_999, 10_000, 10_001][..],
            ),
            (
                TrucAncestry::HasUnconfirmedTrucAncestor,
                1_000,
                &[999, 1_000, 1_001, 10_001][..],
            ),
        ];

        for (ancestry, cap_vb, vsizes) in cases {
            for &vsize in vsizes {
                let (tx, prevout) = spend_at_vsize(vsize);
                let expected = if vsize > cap_vb {
                    Err(TrucSizeError::SizeExceeded {
                        vsize: vsize as u64,
                        limit: cap_vb as u64,
                    })
                } else {
                    Ok(())
                };
                assert_eq!(
                    check_truc_size(&tx, |_| Some(&prevout), ancestry, DEFAULT_BYTES_PER_SIGOP),
                    expected
                );
            }
        }
    }

    #[test]
    fn unknown_ancestry() {
        let cases = [
            (1_000, Ok(())),
            (1_001, Err(TrucSizeError::UnknownAncestry { vsize: 1_001 })),
            (
                10_000,
                Err(TrucSizeError::UnknownAncestry { vsize: 10_000 }),
            ),
            (
                10_001,
                Err(TrucSizeError::SizeExceeded {
                    vsize: 10_001,
                    limit: 10_000,
                }),
            ),
        ];

        for (vsize, expected) in cases {
            let (tx, prevout) = spend_at_vsize(vsize);
            assert_eq!(
                check_truc_size(
                    &tx,
                    |_| Some(&prevout),
                    TrucAncestry::Unknown,
                    DEFAULT_BYTES_PER_SIGOP
                ),
                expected
            );
        }
    }

    #[test]
    fn sigop_cost_exceeds_limit() {
        let (mut tx, prevout) = spend();
        // Legacy multisig outputs count for 80 sigop cost units each.
        let multisig = Builder::new()
            .push_opcode(OP_PUSHNUM_1)
            .push_slice([2; 33])
            .push_opcode(OP_PUSHNUM_1)
            .push_opcode(OP_CHECKMULTISIG)
            .into_script();
        tx.output.extend([(); 3].map(|_| TxOut {
            value: Amount::from_sat(1_000),
            script_pubkey: multisig.clone(),
        }));
        assert!(tx.vsize() < 1_000);

        let check = |bytes_per_sigop| {
            check_truc_size(
                &tx,
                |_| Some(&prevout),
                TrucAncestry::HasUnconfirmedTrucAncestor,
                bytes_per_sigop,
            )
        };
        assert_eq!(check(16), Ok(()));
        assert_eq!(
            check(DEFAULT_BYTES_PER_SIGOP),
            Err(TrucSizeError::SizeExceeded {
                vsize: 1_205,
                limit: 1_000
            })
        );
    }

    #[test]
    fn sigop_adjusted_limits() {
        let (tx, prevout) = spend();
        assert_eq!(sigop_cost(&tx, |_| Some(&prevout)), Ok(1));

        let cases = [
            (TrucAncestry::HasUnconfirmedTrucAncestor, 4_000, Ok(())),
            (
                TrucAncestry::HasUnconfirmedTrucAncestor,
                4_001,
                Err(TrucSizeError::SizeExceeded {
                    vsize: 1_001,
                    limit: 1_000,
                }),
            ),
            (
                TrucAncestry::Unknown,
                4_001,
                Err(TrucSizeError::UnknownAncestry { vsize: 1_001 }),
            ),
            (
                TrucAncestry::NoUnconfirmedTrucAncestor,
                40_001,
                Err(TrucSizeError::SizeExceeded {
                    vsize: 10_001,
                    limit: 10_000,
                }),
            ),
        ];

        for (ancestry, bytes_per_sigop, expected) in cases {
            assert_eq!(
                check_truc_size(&tx, |_| Some(&prevout), ancestry, bytes_per_sigop),
                expected
            );
        }
    }

    #[test]
    fn zero_bytes_per_sigop() {
        let (tx, prevout) = spend();
        assert_eq!(
            check_truc_size(
                &tx,
                |_| Some(&prevout),
                TrucAncestry::HasUnconfirmedTrucAncestor,
                0
            ),
            Ok(())
        );

        let (oversized, oversized_prevout) = spend_at_vsize(1_001);
        assert_eq!(
            check_truc_size(
                &oversized,
                |_| Some(&oversized_prevout),
                TrucAncestry::HasUnconfirmedTrucAncestor,
                0
            ),
            Err(TrucSizeError::SizeExceeded {
                vsize: 1_001,
                limit: 1_000,
            })
        );
    }

    #[test]
    fn missing_prevout() {
        let (tx, _) = spend();
        assert_eq!(
            check_truc_size::<&TxOut, _>(
                &tx,
                |_| None,
                TrucAncestry::NoUnconfirmedTrucAncestor,
                DEFAULT_BYTES_PER_SIGOP
            ),
            Err(TrucSizeError::MissingPrevout(tx.input[0].previous_output))
        );
    }

    #[test]
    fn missing_spending_script() {
        let (mut tx, mut prevout) = spend();
        let script = Builder::new().push_opcode(OP_CHECKSIG).into_script();
        let p2wsh = script.to_p2wsh();
        let non_push_only = Builder::new()
            .push_opcode(OP_NOP)
            .push_slice(push_script(&script))
            .into_script();
        let trailing_small_int = Builder::new().push_opcode(OP_PUSHNUM_1).into_script();
        let cases = [
            (script.to_p2sh(), ScriptBuf::new()),
            (script.to_p2sh(), non_push_only),
            (script.to_p2sh(), trailing_small_int),
            (p2wsh.clone(), ScriptBuf::new()),
            (p2wsh.to_p2sh(), p2sh_script_sig(&p2wsh)),
        ];

        for (script_pubkey, script_sig) in cases {
            prevout.script_pubkey = script_pubkey;
            tx.input[0].script_sig = script_sig;
            tx.input[0].witness = Witness::new();
            assert_eq!(
                check_truc_size(
                    &tx,
                    |_| Some(&prevout),
                    TrucAncestry::NoUnconfirmedTrucAncestor,
                    DEFAULT_BYTES_PER_SIGOP
                ),
                Err(TrucSizeError::MissingSpendingScript(
                    tx.input[0].previous_output
                ))
            );
        }
    }

    #[test]
    fn mixed_spend_sigops() {
        let (mut tx, p2wpkh) = spend();
        // Accurate count is 21 (rust-bitcoin 0.32.102's Script::count_sigops returns 3).
        let spending_script = Builder::new()
            .push_opcode(OP_PUSHNUM_2)
            .push_opcode(OP_CHECKSIG)
            .push_opcode(OP_CHECKMULTISIG)
            .into_script();
        let witness_program = spending_script.to_p2wsh();
        let multi_push_p2sh = Builder::new()
            .push_opcode(OP_PUSHBYTES_0)
            .push_slice([0_u8; 72])
            .push_slice(push_script(&spending_script))
            .into_script();
        let multi_item_witness =
            Witness::from_slice(&[&[][..], &[0_u8; 72][..], spending_script.as_bytes()]);
        let p2a = Builder::new()
            .push_opcode(OP_PUSHNUM_1)
            .push_slice([0x4e, 0x73])
            .into_script();
        let taproot_program = Builder::new()
            .push_opcode(OP_PUSHNUM_1)
            .push_slice([0; 32])
            .into_script();
        let p2pkh = ScriptBuf::new_p2pkh(&PubkeyHash::all_zeros());
        let spends = [
            (spending_script.to_p2sh(), multi_push_p2sh, Witness::new()),
            (
                witness_program.clone(),
                ScriptBuf::new(),
                multi_item_witness.clone(),
            ),
            (
                witness_program.to_p2sh(),
                p2sh_script_sig(&witness_program),
                multi_item_witness,
            ),
            (
                p2wpkh.script_pubkey.to_p2sh(),
                p2sh_script_sig(&p2wpkh.script_pubkey),
                tx.input[0].witness.clone(),
            ),
            (
                taproot_program,
                ScriptBuf::new(),
                Witness::from_slice(&[&[OP_CHECKSIG.to_u8()][..], &[OP_CHECKMULTISIG.to_u8()][..]]),
            ),
            (p2a, ScriptBuf::new(), Witness::new()),
            (
                p2pkh,
                Builder::new().push_slice([0_u8; 72]).into_script(),
                Witness::new(),
            ),
        ];

        let mut prevouts = vec![p2wpkh];
        for (script_pubkey, script_sig, witness) in spends {
            tx.input.push(TxIn {
                previous_output: OutPoint::new(Txid::all_zeros(), prevouts.len() as u32),
                script_sig,
                witness,
                ..Default::default()
            });
            prevouts.push(TxOut {
                value: Amount::from_sat(10_000),
                script_pubkey,
            });
        }

        // Output with one legacy sigop.
        tx.output.push(TxOut {
            value: Amount::from_sat(10_000),
            script_pubkey: Builder::new().push_opcode(OP_CHECKSIG).into_script(),
        });

        let prevout = |outpoint: OutPoint| prevouts.get(outpoint.vout as usize);
        // P2WPKH (1) + P2SH (84) + P2WSH (21) + P2SH-P2WSH (21) + P2SH-P2WPKH (1)
        // + P2TR (0) + P2A (0) + P2PKH (0) + output (4) = 132.
        assert_eq!(sigop_cost(&tx, prevout), Ok(132));
        assert_eq!(
            check_truc_size(
                &tx,
                prevout,
                TrucAncestry::HasUnconfirmedTrucAncestor,
                DEFAULT_BYTES_PER_SIGOP
            ),
            Ok(())
        );
    }

    #[test]
    fn owned_and_cow_prevouts() {
        let (tx, prevout) = spend();
        assert_eq!(
            check_truc_size(
                &tx,
                |_| Some(prevout.clone()),
                TrucAncestry::HasUnconfirmedTrucAncestor,
                DEFAULT_BYTES_PER_SIGOP
            ),
            Ok(())
        );
        assert_eq!(
            check_truc_size(
                &tx,
                |_| Some(Cow::Borrowed(&prevout)),
                TrucAncestry::HasUnconfirmedTrucAncestor,
                DEFAULT_BYTES_PER_SIGOP
            ),
            Ok(())
        );
    }

    #[test]
    fn legacy_script_sig_sigops() {
        let (mut tx, mut prevout) = spend();
        prevout.script_pubkey = ScriptBuf::new_p2pkh(&PubkeyHash::all_zeros());
        tx.input[0].script_sig = Builder::new().push_opcode(OP_CHECKSIG).into_script();
        tx.input[0].witness = Witness::new();
        assert_eq!(sigop_cost(&tx, |_| Some(&prevout)), Ok(4));
    }

    #[test]
    fn accurate_multisig_sigops() {
        let counted = |ops: &[bitcoin::Opcode]| {
            let script = ops
                .iter()
                .fold(Builder::new(), |b, &op| b.push_opcode(op))
                .into_script();
            count_accurate_sigops(&script)
        };
        assert_eq!(counted(&[OP_CHECKSIG, OP_CHECKSIGVERIFY]), 2);
        assert_eq!(counted(&[OP_PUSHNUM_1, OP_CHECKMULTISIG]), 1);
        assert_eq!(counted(&[OP_PUSHNUM_2, OP_CHECKMULTISIG]), 2);
        assert_eq!(counted(&[OP_PUSHNUM_2, OP_CHECKMULTISIGVERIFY]), 2);
        assert_eq!(counted(&[OP_PUSHNUM_16, OP_CHECKMULTISIG]), 16);
        assert_eq!(counted(&[OP_PUSHBYTES_0, OP_CHECKMULTISIG]), 20);
        assert_eq!(counted(&[OP_PUSHNUM_NEG1, OP_CHECKMULTISIG]), 20);
        assert_eq!(counted(&[OP_PUSHNUM_2, OP_NOP, OP_CHECKMULTISIG]), 20);
        assert_eq!(
            counted(&[OP_PUSHNUM_2, OP_CHECKMULTISIG, OP_CHECKMULTISIG]),
            22
        );
        assert_eq!(counted(&[OP_PUSHNUM_2, OP_CHECKSIG, OP_CHECKMULTISIG]), 21);

        // Push bytes clear the preceding small-int opcode.
        let with_push = Builder::new()
            .push_opcode(OP_PUSHNUM_2)
            .push_slice([0xaa])
            .push_opcode(OP_CHECKMULTISIG)
            .into_script();
        assert_eq!(count_accurate_sigops(&with_push), 20);

        // Truncated pushdata stops scanning before trailing sigop bytes.
        let truncated = ScriptBuf::from_bytes(vec![
            OP_CHECKSIG.to_u8(),
            0x05,
            OP_CHECKSIG.to_u8(),
            OP_CHECKMULTISIG.to_u8(),
        ]);
        assert_eq!(count_accurate_sigops(&truncated), 1);
    }
}
