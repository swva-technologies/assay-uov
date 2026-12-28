/-
  assay-uov - a Lean model of the UOV signature scheme
  SPDX-License-Identifier: MIT
-/

module

public import Assay.Kat.Scheme
public import UOV.KeyGen
public import UOV.Sign
public import UOV.Verify

/-!
# The parameter sets as executable signature schemes

Each parameter set as an `Assay.Kat.SignatureScheme`: key generation from 32 bytes of the NIST
generator (`UOV.ParamSet.keygenFromSeed`), signing with a 16-byte salt drawn after the keys
(`UOV.ParamSet.sign`), and verification (`UOV.ParamSet.verify`), with the sizes of the
reference's `api.h`. The known-answer tests (`scripts/KnownAnswerTests.lean`) and the
differential tests against the reference (`scripts/Differential.lean`) both run these.
-/

@[expose] public section

namespace UOV.KatScheme

open Assay.Kat

/-- The runner's view of one parameter set: key generation from 32 bytes of the NIST
generator (`UOV.ParamSet.keygenFromSeed`), signing with a 16-byte salt from it
(`UOV.ParamSet.sign`), and verification (`UOV.ParamSet.verify`). -/
def scheme (p : UOV.ParamSet) : SignatureScheme where
  name := p.name
  rspFile := System.FilePath.mk p.name / s!"PQCsignKAT_{p.secretKeyBytes}.rsp"
  publicKeyBytes := p.publicKeyBytes
  secretKeyBytes := p.secretKeyBytes
  signatureLength := .fixed p.signatureBytes
  keygen rng :=
    let (seed, rng) := Harness.nist.draw rng UOV.skSeedBytes
    some (p.keygenFromSeed seed, rng)
  sign sk msg rng := p.sign sk msg (Harness.nist.draw rng UOV.saltBytes).1
  verify pk msg sig := p.verify pk msg sig

/-- The twelve parameter sets, as the runners check them. -/
def schemes : List SignatureScheme := UOV.allParamSets.map scheme

end UOV.KatScheme
