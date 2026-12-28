# API surface

Headline declarations of `UOV` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests, not a
theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `UOV.ParamSet`, `allParamSets` | `UOV/Parameters.lean` | Data |
| `UOV.sizes_eq_table` (the sizes computed from each shape are the specification's table) | `UOV/Parameters.lean` | Proved |
| `UOV.Field.binaryField` (`GF(16)` and `GF(256)` are Assay's `field4` and `field8`) | `UOV/Field.lean` | Data |
| `UOV.ParamSet.keygenFromSeed` (key pair from the 32-byte secret seed, all three key formats) | `UOV/KeyGen.lean` | Tested (all 1,200 KAT key pairs) |
| `UOV.ParamSet.sign` (the vinegar loop with a fixed salt, all three secret-key formats) | `UOV/Sign.lean` | Tested (all 1,200 KAT signed messages) |
| `UOV.ParamSet.verify` (the public map at the signature against `SHAKE256(M ‖ salt)`) | `UOV/Verify.lean` | Tested (all 1,200 KAT signatures verify; rejection cases) |

Executable functions that are tested only, through `keygenFromSeed`, `sign` and `verify` on all
1,200 KAT key pairs and signed messages (no theorem relates them to a specification yet; the
bridge to `Assay.Multivariate` is milestone U3):

| Functions | Module | What they compute |
|-----------|--------|-------------------|
| `Field.buildMulTable`, `mulTable16`, `mulTable256`, `Field.mulTable`, `gmul` | `UOV/Field.lean` | Field products by table, from Assay's binary-field arithmetic |
| `Field.unpack`, `Field.pack` | `UOV/Field.lean` | `GF(16)` nibble packing (identity for `GF(256)`) |
| `axpy`, `addInto`, `triIndex` | `UOV/Field.lean` | Adding a multiple of a vector into a slice; the offset of an upper-triangular entry |
| `aesCtr` | `UOV/KeyGen.lean` | AES-128-CTR from the zero block (VCVio's `Rijndael.ctrKeystream`, tested there against SP 800-38A) |
| `Shape.expand`, `Shape.p1OPlusP2`, `Shape.p3`, `Shape.sMat` | `UOV/KeyGen.lean` | The seed expansion, `P₁ O + P₂`, `P₃ = upper(Oᵀ (P₁ O + P₂))`, `S = P₁ O + P₂ + P₁ᵀ O` |
| `ginv`, `solve` | `UOV/Sign.lean` | Field inverses by table search; Gauss–Jordan elimination of `L x = r` (`none` when singular) |
| `Shape.evalP1`, `Shape.linearSystem`, `Shape.vinegar`, `Shape.digest`, `Shape.signWith` | `UOV/Sign.lean` | `vᵀ P₁ v`, the rows `vᵀ Sₖ`, `SHAKE256(M ‖ salt ‖ sk_seed ‖ ctr)`, `SHAKE256(M ‖ salt)`, the signature `(v + O x, x) ‖ salt` |
| `Shape.publicMap`, `Shape.verifyWith` | `UOV/Verify.lean` | The public quadratic map `[[P₁, P₂], [0, P₃]]` at a point; the comparison with the digest |
