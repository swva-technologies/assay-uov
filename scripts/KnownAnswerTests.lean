import Assay.Kat
import UOV

/-!
# Known-answer tests

`lake exe kat` checks each parameter set against the official `.rsp` file in
`kat/reference/<set>/` (fetched by `scripts/fetch_kat.sh`) with `Assay.Kat.Runner`: the layout, the harness's seeds
and messages, the keys, the signed messages, verification and rejection cases. The environment
variables `KAT_KEYGEN_TESTS`, `KAT_SIGN_TESTS`, `KAT_VERIFY_TESTS`, `KAT_REJECT_TESTS`,
`KAT_FIRST` and `KAT_FILES` choose how much to run.
-/

open Assay.Kat

/-- The runner's view of one parameter set: key generation from 32 bytes of the NIST
generator (`UOV.ParamSet.keygenFromSeed`). Signing and verification are not modelled yet, so
run with zero signature, verification and rejection tests. -/
def scheme (p : UOV.ParamSet) : SignatureScheme where
  name := p.name
  rspFile := System.FilePath.mk p.name / s!"PQCsignKAT_{p.secretKeyBytes}.rsp"
  publicKeyBytes := p.publicKeyBytes
  secretKeyBytes := p.secretKeyBytes
  signatureLength := .fixed p.signatureBytes
  keygen rng :=
    let (seed, rng) := Harness.nist.draw rng UOV.skSeedBytes
    some (p.keygenFromSeed seed, rng)
  sign _ _ _ := none
  verify _ _ _ := false

/-- The parameter sets the runner checks. -/
def schemes : List SignatureScheme := UOV.allParamSets.map scheme

def main : IO Unit := do
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
