/-
  assay-uov - a Lean model of the UOV signature scheme
  SPDX-License-Identifier: MIT
-/

module
public import UOV.SaltSign
public import Assay.RandomOracle.ChallengeOracle

/-!
# EUF-CMA of the round-3 signer from a signing distinguisher

Round-3 UOV signs with one fresh salt and retries the vinegar vector, derived from the secret
seed, until the oil system is invertible. Its signatures are not close in distribution to the
programming simulator `simSign` (the vinegar avoids the about `1/q` of vectors whose system is
singular), so no statistical argument removes `SimulatesSigner`. This file replaces it by the
advantage of a named distinguisher in a keyed challenge game: given the public key, tell an
oracle that signs uniform digests with fresh salts (`honestDraw`) from one that returns uniform
signature vectors with their images (`simDraw`). That the advantage is small is the
many-sample assumption that honest signature vectors look uniform.
-/

@[expose] public section

namespace UOV

open Assay Assay.RandomOracle OracleComp OracleSpec ENNReal

namespace ParamSet

variable (p : ParamSet)

/-- The signature on the salt `ρ` against the digest `t`: the reference's signing, empty if all
256 vinegar attempts fail. -/
def signAt (sk msg : ByteArray) (ρ : Salt) (t : p.Digest) : ByteArray :=
  (p.signDigest sk msg ρ.val t.val).getD ByteArray.empty

/-- The signer of one message as Assay's salt-retrying signer with a single attempt, which
always accepts and signs from the salt. -/
noncomputable def oneSaltSign (sk msg : ByteArray) :
    OracleComp (unifSpec + p.cmaHashSpec) ByteArray :=
  retrySign (k := saltBytes) (R := p.Digest) (hs₂ := []ₒ) (pure ())
    (fun _ t => some (pure fun ρ => p.signAt sk msg ρ t)) (fun f ρ => f ρ) ByteArray.empty 1 msg

/-- **Signing is one-salt retry signing.** -/
theorem signQ_eq_oneSaltSign (sk msg : ByteArray) : p.signQ sk msg = p.oneSaltSign sk msg := by
  simp [signQ, oneSaltSign, retrySign, retryLoop, digestQuery, signAt]

/-- **The honest draw**: a fresh salt and a uniform digest, the signature on them, and the
digest to write at `M ‖ salt`. It uses the secret key. -/
noncomputable def honestDraw (keys : ByteArray × ByteArray) (msg : ByteArray) :
    ProbComp (ByteArray × Option (ByteArray × p.Digest)) := do
  let ρ ← ($ᵗ Salt : ProbComp Salt)
  let t ← ($ᵗ p.Digest : ProbComp p.Digest)
  pure (p.signAt keys.2 msg ρ t, some (msg ++ ρ.val, t))

/-- **The simulated draw**: a fresh salt and a uniform signature vector, with the digest that
it verifies against. It uses only the public key. -/
noncomputable def simDraw (keys : ByteArray × ByteArray) (msg : ByteArray) :
    ProbComp (ByteArray × Option (ByteArray × p.Digest)) :=
  p.saltDraw keys.1 msg

/-- The signer's public input: the message; its state: the cache. -/
def drawInput (_pk msg : ByteArray) (c : p.cmaHashSpec.QueryCache) :
    ProbComp (ByteArray × p.cmaHashSpec.QueryCache) :=
  pure (msg, c)

/-- The signer's finish: the drawn signature, and the drawn digest written to the cache. -/
def drawFinish (_pk _msg : ByteArray) (c : p.cmaHashSpec.QueryCache)
    (w : ByteArray × Option (ByteArray × p.Digest)) :
    ProbComp (ByteArray × p.cmaHashSpec.QueryCache) :=
  pure (w.1, writeAcc w.2 c)

/-- **The signing distinguisher**: given the public key, it runs the forger's chosen-message
game, answers each signing query by a query to the challenge oracle, and returns the forgery
judge's verdict. It never sees the secret key. -/
noncomputable def signingDistinguisher
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (pk : ByteArray) :
    OracleComp (ChalSpec ByteArray (ByteArray × Option (ByteArray × p.Digest))) Bool :=
  keyedSignerReduction p.drawInput p.drawFinish main (forgeryJudge p.verifyQ) pk

/-- **The signing advantage** of a distinguisher: how well, given the public key, it tells the
oracle of honest signatures on uniform digests (`honestDraw`) from that of uniform signature
vectors with their images (`simDraw`). -/
noncomputable def signingAdvantage
    (D : ByteArray → OracleComp (ChalSpec ByteArray (ByteArray × Option (ByteArray × p.Digest)))
      Bool) : ENNReal :=
  keyedChalAdvantage p.keygen p.honestDraw p.simDraw D

/-- The fresh signer: a fresh salt and digest, written to the cache. -/
theorem freshSigner_oneSalt (sk msg : ByteArray) (pk : ByteArray)
    (c : p.cmaHashSpec.QueryCache) :
    freshSigner (k := saltBytes) (R := p.Digest) (hs₂ := []ₒ) (pure ())
        (fun _ t => some (pure fun ρ => p.signAt sk msg ρ t)) (fun f ρ => f ρ) ByteArray.empty 1
        msg c =
      keyedSamplingSigner p.drawInput p.drawFinish p.honestDraw pk sk msg c := by
  simp [freshSigner, freshLoop, keyedSamplingSigner, samplingSigner, drawInput, drawFinish,
    honestDraw, writeAcc]

/-- The simulated draw's signer is the programming signer of `simSign`. -/
theorem keyedSamplingSigner_simDraw (pk sk msg : ByteArray) (c : p.cmaHashSpec.QueryCache) :
    keyedSamplingSigner p.drawInput p.drawFinish p.simDraw pk sk msg c =
      progSigner (p.simSign pk) msg c := by
  rw [← p.retrySim_saltDraw, progSigner_retrySim]
  simp [keyedSamplingSigner, samplingSigner, drawInput, drawFinish, simDraw]

/-- **The signing simulator assumption holds up to the signing advantage.** For a forger making
at most `qS` signing and `qH` digest queries, the game with the scheme's signer is won at most
the signing advantage of `signingDistinguisher` plus `(qS · qH + C(qS, 2)) / |salts|` (a salt
the forger or an earlier signature already hashed) more often than the game with `simSign`. -/
theorem simulatesSigner_signingAdvantage
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    p.SimulatesSigner main (p.signingAdvantage (p.signingDistinguisher main) +
      (qS * qH + qS.choose 2) / Fintype.card Salt) := by
  -- Strategy: the real signer is within the salt-collision term of the fresh signer
  -- (Assay's `measureETVDist_retrySign_le` with one attempt); the fresh signer samples from
  -- `honestDraw`, which the keyed challenge game swaps for `simDraw`, whose signer is
  -- `simSign`'s programming signer.
  set fresh : ByteArray → ByteArray → ByteArray → p.cmaHashSpec.QueryCache →
      ProbComp (ByteArray × p.cmaHashSpec.QueryCache) :=
    fun pk sk msg c => keyedSamplingSigner p.drawInput p.drawFinish p.honestDraw pk sk msg c
  have hreal := (cmaExperiment_le_of_signer_close p.keygen p.verifyQ fresh
    (realSigner p.sigAlg.sign)
    (ζ := 0) (β := 1 / Fintype.card Salt) (g := 1)
    (saltedCount p.Digest []ₒ) (by simp [saltedCount, saltedNum]) saltedCount_cacheQuery_le
    (fun pk sk _ msg c => by
      let _ : MeasurableSpace (ByteArray × p.cmaHashSpec.QueryCache) := ⊤
      have h := measureETVDist_retrySign_le (k := saltBytes) (R := p.Digest) (hs₂ := []ₒ)
        (pure ()) (fun _ t => some (pure fun ρ => p.signAt sk msg ρ t)) (fun f ρ => f ρ)
        ByteArray.empty 1 msg c
      rw [p.freshSigner_oneSalt sk msg pk c] at h
      refine (measureETVDist_comm _ _).trans_le ?_
      simp only [realSigner, sigAlg, p.signQ_eq_oneSaltSign, fresh]
      refine h.trans_eq ?_
      rw [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2)]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero, zero_add, div_eq_mul_inv])
    (fun pk sk _ msg c z hz => by
      simp only [fresh, keyedSamplingSigner, samplingSigner, drawInput, drawFinish, honestDraw,
        pure_bind, bind_assoc, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨ρ, -, t, -, rfl⟩ := hz
      simpa [writeAcc] using saltedCount_cacheQuery_le c (.inl (msg ++ ρ.val)) t)
    main hS hH).1
  have hswap := signerGame_le_keyedChalAdvantage p.keygen p.drawInput p.drawFinish p.honestDraw
    p.simDraw main (forgeryJudge p.verifyQ)
  have hsim : keyedSamplingSigner p.drawInput p.drawFinish p.simDraw =
      fun pk (_ : ByteArray) => progSigner (p.simSign pk) := by
    funext pk sk msg c
    exact p.keyedSamplingSigner_simDraw pk sk msg c
  rw [hsim] at hswap
  unfold SimulatesSigner
  refine hreal.trans ?_
  rw [cmaExperiment_eq_signerGame, ← prEvent_eq_evalDist_singleton]
  calc _ ≤ _ + _ := add_le_add hswap le_rfl
    _ = _ := by
      simp only [signingAdvantage, zero_add, mul_one, mul_zero, div_eq_mul_inv, one_mul]
      unfold signingDistinguisher
      ring

/-- **EUF-CMA of round-3 UOV in the random-oracle model, from the signing advantage.** For a
forger making at most `qS` signing and `qH` digest queries, the chosen-message advantage is at
most `qH + 1` times the probability that the named solver inverts the public map at a uniform
digest, plus the signing advantage of the named `signingDistinguisher`, plus
`(qS · qH + C(qS, 2)) / |salts|`. No simulator assumption: the distinguisher's advantage is the
term that the many-sample assumption makes small. -/
theorem unforgeableAdvantage_le_signingAdvantage
    (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        (p.signingAdvantage (p.signingDistinguisher adv.main) +
          (qS * qH + qS.choose 2) / Fintype.card Salt) :=
  p.unforgeableAdvantage_le adv hS hH (p.simulatesSigner_signingAdvantage adv.main hS hH)

end ParamSet

end UOV
