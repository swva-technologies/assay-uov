/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

import Assay.Kat.Differential
import UOV.KatScheme

/-!
# Differential tests against the reference implementation

Runs the executable model of each parameter set (`UOV.KatScheme`) beside the round-3 reference
implementation, through Assay's differential runner (`Assay.Kat.Differential`), on fresh random
inputs rather than the known-answer tests' 100: the keys and signed messages must be byte-equal,
and verification must give the reference's verdict on the honest signature and on modified
inputs. `scripts/build_reference.sh` first unpacks the reference from NIST's round-3 package
(the one the known-answer tests are regenerated from) and builds, per parameter set, Assay's
driver of the NIST API with the reference's sources, under AddressSanitizer and UBSan, into
`.lake/reference/`.

`DIFF_CASES` (default 10), `DIFF_TAMPER` (default 8), `DIFF_SEED`, `DIFF_MAX_MLEN` and
`DIFF_FILES` (parameter-set names, as `KAT_FILES`) bound the run.
-/

open Assay.Kat UOV.KatScheme

/-- Compare every selected parameter set with the reference; any disagreement raises an
error. -/
def main : IO Unit := do
  let cfg ← Differential.Config.fromEnv
  Differential.run cfg <| schemes.map fun s =>
    (s, Differential.Reference.ofProcess s.name s!".lake/reference/{s.name}")
