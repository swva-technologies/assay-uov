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
