/-
  UOV on Assay
-/

import Lake
open Lake DSL

package assayUov where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "82cdda2b6a34181d7669d627b405e4632a523a22"

@[default_target]
lean_lib UOV where
  srcDir := "."
  globs := #[.andSubmodules `UOV]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"
