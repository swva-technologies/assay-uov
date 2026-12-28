# assay-uov

A Lean 4 model of the UOV signature scheme on
[Assay](https://github.com/swva-technologies/assay): the reference specification as
executable Lean, checked byte for byte against the reference's known-answer tests, with
theorems on the same definitions.

**Target.** UOV round 3 (NIST's additional signatures): the reference in NIST's round-3
package and the UOV team's official known-answer tests, pinned by SHA-256 in
[`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets | the twelve round-3 sets, sizes proved equal to the specification's table |
| Key generation, signing, verification | executable; all 1,200 KAT key pairs and signed messages reproduced |
| Known-answer tests | every key pair, signed message and verification of the twelve sets; rejection cases |
| Differential tests | the twelve sets against the round-3 reference under ASan and UBSan, on random inputs and modified signatures (`lake exe diff`) |
| Correctness | proved: honest signatures verify, every parameter set and key format (`ParamSet.verify_sign`) |
| Security theorems | proved: EUF-NMA in the random-oracle model is at most `q + 1` times the probability of inverting the public map at a uniform digest (`ParamSet.prEvent_nmaExperiment_le`); no hardness of inversion is assumed. EUF-CMA proved under the named assumption `SimulatesSigner` (the scheme's signatures look like a simulator's that programs the digest): at most `qH + 1` times inversion plus the assumption's `ε` (`ParamSet.unforgeableAdvantage_le`). EUF-CMA of the salted variant (specification Appendix A) proved with no simulator assumption: inversion plus salt-collision terms plus `qS` times the expected failure of `K` salts (`ParamSet.unforgeableAdvantage_saltSigAlg_le`). EUF-CMA of the round-3 scheme proved with no simulator assumption: inversion plus the advantage of the named signing distinguisher (small under a many-sample assumption that honest signatures look uniform given the public key) plus a salt-collision term (`ParamSet.unforgeableAdvantage_le_signingAdvantage`) |

Each theorem's status (Proved, Proved under assumption, Statement only, Tested) is in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); cite results only with it.

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the UOV library
./scripts/fetch_kat.sh          # the official KATs into kat/reference/ (regenerated, SHA-256 checked)
lake exe kat                    # known-answer tests (KAT_KEYGEN_TESTS, KAT_SIGN_TESTS,
                                #   KAT_VERIFY_TESTS, KAT_REJECT_TESTS, KAT_FIRST,
                                #   KAT_FILES=<name>,...)
./scripts/build_reference.sh    # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it (DIFF_CASES, DIFF_TAMPER,
                                #   DIFF_SEED, DIFF_MAX_MLEN, DIFF_FILES=<name>,...)
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule, the known-answer tests and the differential tests against the reference.
