/-
  UOV on Assay
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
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
require assay from git "https://github.com/swva-technologies/assay" @ "1333a4e8dd0c58972da4fcadd1db9b05577ef73c"

@[default_target]
lean_lib UOV where
  srcDir := "."
  globs := #[.andSubmodules `UOV]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"

-- Differential tests against the reference implementation, built by
-- `scripts/build_reference.sh` under the sanitizers.
lean_exe diff where
  root := `Differential
  srcDir := "scripts"
