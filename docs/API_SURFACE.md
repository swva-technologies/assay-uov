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
