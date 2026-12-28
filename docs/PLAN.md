# Plan

## Target

| Item | Value |
|------|-------|
| Reference | NIST's round-3 submission package [`UOV-R3.zip`](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV-R3.zip), SHA-256 `13a1c0e9b3c17022c79e611f27e1210471d7ee0a65b4df6cccb872e8b115c7b9` (files dated 2026-09-01); `Reference_Implementation/` |
| Specification | `UOV_Specification_R3.pdf` from the same page, SHA-256 `ce9044adf1b4e407467968438fa66794882bcaa6411d3509bed72ff54380181a` |
| Known-answer tests | The UOV team's archive on Google Drive (file `1mwf6Rj2TdQmLRLj04T6MkESF_D-GwyCt`, linked from the package's `KAT/KAT_download_link.txt`), SHA-256 `8c876ecfc688ba920cb4688f634c98017436ce271b4be498996368bec0418410`: 12 parameter sets × 100 tests. Every file equals the one the package's reference regenerates, so `scripts/fetch_kat.sh` regenerates them and checks each file's SHA-256 |
| Parameter sets | `uov-Is` (`GF(16)`, n = 160, m = 64), `uov-Ip` (`GF(256)`, 119, 45), `uov-III` (193, 72), `uov-V` (259, 96), each classic, pkc and pkc_skc |

## The scheme contract

A scheme joins Assay when this repository has (Assay `docs/DEVELOPMENT.md` § 4.5):

| # | Item | Status |
|---|------|--------|
| 1 | A pinned target (above) | done |
| 2 | The pinned chain: Assay at a commit, `lean-toolchain` equal to Assay's | done |
| 3 | Parameter sets as data, sizes proved equal to the specification's tables | done (`sizes_eq_table`) |
| 4 | Executable key generation, signing and verification on byte arrays | done |
| 5 | All official known-answer tests reproduced through `Assay.Kat.Runner` | done (all 1,200 key pairs and signed messages) |
| 6 | Specification quirks recorded (`docs/DEVELOPMENT.md`) | |
| 7 | Bridge theorems, or each executable function listed as tested only | |
| 8 | Correctness: honest signatures verify, for every parameter set | |
| 9 | Security: the scheme's notion as a bound on a named reduction under named assumptions | |
| 10 | The shared gates in CI (`assay-gates.yml`) | done |
| 11 | Differential tests against the reference (`Assay.Kat.Differential`, the `differential-command` of the gates) | done |

## Milestones

One pull request per milestone, each with every test passing locally.

- **U0 scaffold**: the template, the twelve parameter sets with their sizes proved equal to
  the specification's table, the KATs regenerated and SHA-256 checked, their layout checked in
  CI.
- **U1 key generation**: `GF(16)`/`GF(256)` vectors and matrices on bytes (Assay's
  `BinaryField`), SHAKE256 and the AES-128-CTR expansion of `P₁`, `P₂` (VCVio), `P₃`, the three
  key formats; every KAT key pair.
- **U2 signing and verification**: the vinegar loop, Gaussian elimination with the reference's
  singularity test, the public map; every KAT signature, verification and rejection cases.
- **U3 bridge and correctness** (done): the byte-level functions compute Assay's
  `Multivariate.publicSystem` and signing identity; honest signatures verify
  (`ParamSet.verify_sign`).
- **U4 security**: EUF-NMA in the random-oracle model reduced to inverting the public map at a
  uniform digest, with the factor `q + 1` (done: `ParamSet.prEvent_nmaExperiment_le`, on
  Assay's `prEvent_romImpl_withFinal_eq`); EUF-CMA under a named signer-simulation assumption
  (done: `ParamSet.unforgeableAdvantage_le` under `SimulatesSigner`; round-3 UOV redraws the
  vinegar, not the salt, so no published proof covers it); EUF-CMA without that assumption for the
  salt-redrawing variant (specification Appendix A, as corrected by Kosuge and Xagawa; done:
  `ParamSet.unforgeableAdvantage_saltSigAlg_le`, on Assay's `cmaExperiment_retrySign_le` and
  `measureETVDist_retryCore_preimage_le`).
- **U5 differential tests** against the reference built under ASan and UBSan (done:
  `scripts/build_reference.sh`, `lake exe diff` on `UOV.KatScheme`, all twelve sets).
- **U6** an EUF-CMA proof for the vinegar-redrawing scheme itself, from a decisional
  assumption that discharges U4's simulation assumption (done:
  `ParamSet.unforgeableAdvantage_le_signingAdvantage`, the many-sample assumption as the advantage
  of the named `signingDistinguisher`, on Assay's `signerGame_le_keyedChalAdvantage`).
