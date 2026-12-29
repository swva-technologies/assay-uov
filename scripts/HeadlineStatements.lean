/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

import UOV

/-!
# Headline statement freeze

Each `example` restates a headline theorem of `UOV` and proves it by the theorem itself.
If a pull request changes what a headline theorem claims, this file stops compiling, and the
edit to it is where reviewers see the change of claim. CI runs
`lake env lean scripts/HeadlineStatements.lean`. List each theorem of `docs/API_SURFACE.md`
here as it is proved.
-/

example :
    [UOV.shapeIp, UOV.shapeIs, UOV.shapeIII, UOV.shapeV].map (fun s => (s.name,
      s.expandedPublicKeyBytes, s.expandedSecretKeyBytes, s.compressedPublicKeyBytes,
      s.signatureBytes)) =
      [("Ip", 321300, 278087, 46591, 135), ("Is", 412160, 348704, 66576, 96),
       ("III", 1347912, 1167440, 189232, 209), ("V", 3232320, 2801024, 446992, 275)] :=
  UOV.sizes_eq_table

example (p : UOV.ParamSet) (hp : p ∈ UOV.allParamSets) (skSeed msg salt sig : ByteArray)
    (hseed : skSeed.size = UOV.skSeedBytes) (hsalt : salt.size = UOV.saltBytes)
    (h : p.sign (p.keygenFromSeed skSeed).2 msg salt = some sig) :
    p.verify (p.keygenFromSeed skSeed).1 msg sig = true :=
  UOV.ParamSet.verify_sign p hp skSeed msg salt sig hseed hsalt h

-- EUF-NMA in the random-oracle model is at most `q + 1` times the probability that the named
-- solver inverts the public map at a uniform digest.
example (p : UOV.ParamSet) (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray))
    (hA : ∀ pk, (A pk).IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let b ← p.nmaExperiment A}[b = true] ≤
      (q + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver q A)}[b = true] :=
  p.prEvent_nmaExperiment_le q A hA

-- EUF-CMA in the random-oracle model, under the named simulator assumption: at most `qH + 1`
-- times the probability that the named solver inverts the public map, plus `ε`.
example (p : UOV.ParamSet) (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    {ε : ENNReal}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH)
    (hsim : p.SimulatesSigner adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] + ε :=
  p.unforgeableAdvantage_le adv hS hH hsim

-- EUF-CMA of salted UOV (specification Appendix A) in the random-oracle model, with no simulator
-- assumption: inversion, salt collisions, and `qS` times the expected failure of `K` salts.
example (p : UOV.ParamSet) (hp : p ∈ UOV.allParamSets) (K : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (p.saltSigAlg K)) {qS qH : ℕ}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        ((qS * (K.choose 2 / Fintype.card UOV.ParamSet.Salt) +
          (qS * qH + qS.choose 2 * K) * (K / Fintype.card UOV.ParamSet.Salt)) +
        qS * (K * ((qH + 1 + qS) / Fintype.card UOV.ParamSet.Salt))) +
        qS * p.saltFailureAvg K :=
  p.unforgeableAdvantage_saltSigAlg_le hp K adv hS hH

-- EUF-CMA of the round-3 scheme in the random-oracle model, with no simulator assumption:
-- inversion, the advantage of the named signing distinguisher, and salt collisions.
example (p : UOV.ParamSet) (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        (p.signingAdvantage (p.signingDistinguisher adv.main) +
          (qS * qH + qS.choose 2) / Fintype.card UOV.ParamSet.Salt) :=
  p.unforgeableAdvantage_le_signingAdvantage adv hS hH
