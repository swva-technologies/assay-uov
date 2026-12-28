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
| `UOV.Field.binaryField` (`GF(16)` and `GF(256)` are Assay's `field4` and `field8`), `Field.mulTable`, `Field.pack`, `Field.unpack`, `axpy` | `UOV/Field.lean` | Executable |
| `UOV.ParamSet.keygenFromSeed` (key pair from the 32-byte secret seed, all three key formats) | `UOV/KeyGen.lean` | Tested (all 1,200 KAT key pairs) |
