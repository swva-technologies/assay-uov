# API surface

Headline declarations of `UOV` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests and the
differential tests against the reference, not a theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `UOV.ParamSet`, `allParamSets` | `UOV/Parameters.lean` | Data |
| `UOV.sizes_eq_table` (the sizes computed from each shape are the specification's table) | `UOV/Parameters.lean` | Proved |
| `UOV.Field.binaryField` (`GF(16)` and `GF(256)` are Assay's `field4` and `field8`) | `UOV/Field.lean` | Data |
| `UOV.ParamSet.keygenFromSeed` (key pair from the 32-byte secret seed, all three key formats) | `UOV/KeyGen.lean` | Tested (all 1,200 KAT key pairs; differential tests) |
| `UOV.ParamSet.sign` (the vinegar loop with a fixed salt, all three secret-key formats) | `UOV/Sign.lean` | Tested (all 1,200 KAT signed messages; differential tests) |
| `UOV.ParamSet.verify` (the public map at the signature against `SHAKE256(M ‖ salt)`) | `UOV/Verify.lean` | Tested (all 1,200 KAT signatures verify; rejection cases; differential tests on modified inputs) |
| `UOV.ParamSet.verify_sign` (for every parameter set, a signature `sign` returns under the secret key of `keygenFromSeed` verifies under its public key, in all three key formats) | `UOV/Correctness.lean` | Proved |
| `UOV.ParamSet.prEvent_nmaExperiment_le` (EUF-NMA with the digest `SHAKE256(M ‖ salt)` modelled as a random oracle: a forger making at most `q` hash queries forges with probability at most `q + 1` times the probability that the named solver `embedSolver q A` inverts the public map of a generated key at a uniform digest; nothing is assumed about inversion) | `UOV/Security.lean` | Proved |
| `UOV.ParamSet.unforgeableAdvantage_le` (EUF-CMA of the scheme in the random-oracle model, `sigAlg`: for a forger making at most `qS` signing and `qH` digest queries, the advantage is at most `qH + 1` times the probability that the named solver `embedSolver qH (overlayNmaForger adv.main)` inverts the public map at a uniform digest, plus `ε`) | `UOV/Unforgeable.lean` | Proved under assumption: `SimulatesSigner adv.main ε` (the game with the scheme's signer is won at most `ε` more often than the game with the programming simulator `simSign`) |
| `UOV.ParamSet.signerGame_simSign_le` (with the programming simulator as signer, the forgery judge accepts at most as often as `overlayNmaForger` forges without signatures), `simSign`, `sigAlg`, `sign_eq_signDigest` | `UOV/Unforgeable.lean` | Proved |
| `UOV.ParamSet.unforgeableAdvantage_le_signingAdvantage` (EUF-CMA of the round-3 scheme `sigAlg` in the random-oracle model, with no simulator assumption: for a forger making at most `qS` signing and `qH` digest queries, the advantage is at most `qH + 1` times the probability that the named solver `embedSolver qH (overlayNmaForger adv.main)` inverts the public map at a uniform digest, plus the signing advantage of the named `signingDistinguisher adv.main`, plus `(qS · qH + C(qS, 2)) / |salts|`) | `UOV/SigningSwap.lean` | Proved; the signing-advantage term is small under the many-sample assumption that, given the public key, honest signatures on uniform digests with fresh salts (`honestDraw`) look like uniform signature vectors with their images (`simDraw`) |
| `UOV.ParamSet.simulatesSigner_signingAdvantage` (`SimulatesSigner` holds with `ε` the signing advantage of `signingDistinguisher` plus the salt-collision term), `signingAdvantage`, `signingDistinguisher`, `honestDraw`, `simDraw`, `signQ_eq_oneSaltSign` | `UOV/SigningSwap.lean` | Proved |
| `UOV.ParamSet.unforgeableAdvantage_saltSigAlg_le` (EUF-CMA of the salted signer of the specification's Appendix A in the random-oracle model, `saltSigAlg K`: the vinegar fixed per signature, up to `K` salts until the oil system has a solution, then a uniform solution. For a forger making at most `qS` signing and `qH` digest queries, the advantage is at most `qH + 1` times the probability that the named solver `embedSolver qH (overlayNmaForger adv.main)` inverts the public map at a uniform digest, plus salt-collision terms in `K`, `qS`, `qH` and the 16-byte salt space, plus `qS · saltFailureAvg K`, the expected share of digests outside the oil system's image to the power `K`; `saltFailureAvg_le` bounds it by `(1 - 1/|Digest|)^K`) | `UOV/SaltSign.lean` | Proved (no simulator assumption; the salted variant, not the round-3 signer the KATs check) |
| `UOV.ParamSet.measureETVDist_saltCore_le` (for an honest key, `K` salts are within `saltFailure` of a uniform salt and signature vector), `retrySim_saltDraw` (that draw is `simSign`), `saltSign`, `saltSigAlg` | `UOV/SaltSign.lean` | Proved |
| `UOV.Shape.publicMap_sigVec` (at `(x_v + O y, y)` the public map is `affVal`, affine in `y`), `sigVec_bijective` | `UOV/SaltSign.lean` | Proved |
| `UOV.Shape.vecEquiv` (field vectors and packed byte strings of their size are in bijection, `packVec`), `Field.elemEquiv` | `UOV/SaltEncoding.lean` | Proved |
| `UOV.ParamSet.verify_eq_verifyDigest` (verification is verification against the digest `SHAKE256(M ‖ salt)`), `nmaExperiment`, `inversionExperiment`, `embedSolver` | `UOV/Security.lean` | Proved / Data |
| `UOV.Shape.verifyWith_signWith` (the same on expanded keys, for any shape whose sizes fit) | `UOV/Correctness.lean` | Proved |
| `UOV.Shape.val_publicMap` (the public map's coordinate `k` is `x_vᵀ P₁ₖ x_v + x_vᵀ P₂ₖ x_o + x_oᵀ P₃ₖ x_o` on the stored matrices) | `UOV/Model.lean` | Proved |
| `UOV.Shape.val_evalP1`, `val_linearSystem` (signing's `x_vᵀ P₁ₖ x_v` and rows `x_vᵀ Sₖ`) | `UOV/Model.lean` | Proved |
| `UOV.Shape.rectMat_sMat`, `p3Mat_p3` (key generation's `S` and `P₃` are Assay's `signMatrix` and `publicP3`) | `UOV/KeyGenModel.lean` | Proved |
| `UOV.Field.pack_unpack`, `unpack_pack` (nibble packing round trips) | `UOV/Packing.lean` | Proved |

Executable functions and what is proved about them. Those marked tested are checked through
`keygenFromSeed`, `sign` and `verify` on all 1,200 KAT key pairs and signed messages; the
correctness theorem `verify_sign` does not depend on them beyond their output sizes:

| Functions | Module | What they compute | Status |
|-----------|--------|-------------------|--------|
| `Field.buildMulTable`, `Field.mulTable`, `gmul` | `UOV/Field.lean` | Field products by table, from Assay's binary-field arithmetic | Proved (`Field.val_gmul`, `UOV/FieldModel.lean`) |
| `Field.unpack`, `Field.pack` | `UOV/Field.lean` | `GF(16)` nibble packing (identity for `GF(256)`) | Proved (`UOV/Packing.lean`) |
| `axpy`, `addInto` | `UOV/Field.lean` | Adding a multiple of a vector, or a vector, into a slice (on Assay's `pointwise`; upper-triangular offsets are Assay's `triIndex`) | Proved (`UOV/Folds.lean`) |
| `aesCtr` | `UOV/KeyGen.lean` | AES-128-CTR from the zero block (VCVio's `Rijndael.ctrKeystream`, tested there against SP 800-38A) | Tested |
| `Shape.expand` | `UOV/KeyGen.lean` | The seed expansion of `O`, `P₁`, `P₂` | Tested |
| `Shape.p1OPlusP2`, `Shape.p3`, `Shape.sMat` | `UOV/KeyGen.lean` | `P₁ O + P₂`, `P₃ = upper(Oᵀ (P₁ O + P₂))`, `S = P₁ O + P₂ + P₁ᵀ O` | Proved (`UOV/KeyGenModel.lean`) |
| `ginv`, `solve` | `UOV/Sign.lean` | Field inverses by table search; Gauss–Jordan elimination of `L x = r` (`none` when singular) | Tested; signing checks `L x = r` before using a solution |
| `Shape.vinegar`, `Shape.digest` | `UOV/Sign.lean` | `SHAKE256(M ‖ salt ‖ sk_seed ‖ ctr)`, `SHAKE256(M ‖ salt)` | Tested |
| `Shape.evalP1`, `Shape.linearSystem`, `Shape.applySystem`, `Shape.signWith` | `UOV/Sign.lean` | `vᵀ P₁ v`, the rows `vᵀ Sₖ`, `L x`, the signature `(v + O x, x) ‖ salt` | Proved (`UOV/Model.lean`, `UOV/Correctness.lean`) |
| `Shape.publicMap`, `Shape.verifyWith` | `UOV/Verify.lean` | The public quadratic map `[[P₁, P₂], [0, P₃]]` at a point; the comparison with the digest | Proved (`UOV/Model.lean`) |
