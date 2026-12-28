/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Security
public import Assay.RandomOracle.Overlay

/-!
# Unforgeability under chosen messages, under a named simulation assumption

The scheme in the random-oracle model: a uniform 16-byte salt, the digest of `M ‖ salt` from the
random oracle, the reference's signing on that digest (`signDigest`, which is `sign` at
`SHAKE256(M ‖ salt)`, `sign_eq_signDigest`), and verification against the oracle's digest.

Chosen-message security reduces to no-message security through a simulator that signs from the
public key alone: it draws a salt and a signature vector `x` uniformly and programs the digest
of `M ‖ salt` to the public map at `x` (`simSign`). That the scheme's signatures look like the
simulator's is **assumed** (`SimulatesSigner`): round-3 UOV redraws the vinegar with the salt
fixed, and no published proof covers it. With the simulator as signer, Assay's overlay
reduction (`signerGame_progSigner_le`) gives a no-message forger; its bad event, the judge
asking a programmed input, never happens, because the judge asks only the forgery's message and
salt, and a programmed input is a signed message and a salt of the same length.

## Main definitions

* `ParamSet.sigAlg`: the scheme in the random-oracle model.
* `ParamSet.simSign`: the signing simulator; `ParamSet.SimulatesSigner`: the assumption.
* `ParamSet.overlayNmaForger`: the no-message forger built from a chosen-message forger.

## Main results

* `ParamSet.signerGame_simSign_le`: the simulator's game is at most the no-message game of
  `overlayNmaForger`.
* `ParamSet.unforgeableAdvantage_le`: EUF-CMA ≤ `(qH + 1)` times inversion by the named solver,
  plus the assumption's `ε`.
-/

@[expose] public section

open OracleComp OracleSpec Assay.RandomOracle VCVio.Algorithms Assay.Kat.Bytes

namespace UOV

namespace Shape

variable (s : Shape)

/-- One attempt of signing, as `signAttempt`, against the digest `d`. -/
def signAttemptDigest (skSeed o p1 sMat msg salt d : ByteArray) (ctr : Nat) : Option ByteArray :=
  let y := s.field.unpack d
  let vin := s.vinegar msg salt skSeed ctr
  let r := addInto (s.evalP1 p1 vin) 0 y 0 s.m
  let l := s.linearSystem sMat vin
  match solve s.field.mulTable s.m l r with
  | none => none
  | some x =>
    if s.solves l x r then some (s.field.pack (s.signatureVector o vin x) ++ salt) else none

/-- Signing, as `signWith`, against the digest `d`. -/
def signWithDigest (skSeed o p1 sMat msg salt d : ByteArray) : Option ByteArray :=
  (List.range 256).findSome? (s.signAttemptDigest skSeed o p1 sMat msg salt d)

/-- Signing is signing against the digest `SHAKE256(M ‖ salt)`. -/
theorem signWith_eq_signWithDigest (skSeed o p1 sMat msg salt : ByteArray) :
    s.signWith skSeed o p1 sMat msg salt =
      s.signWithDigest skSeed o p1 sMat msg salt (s.digest msg salt) :=
  rfl

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- Sign, as `sign`, against the digest `d`. -/
def signDigest (sk msg salt d : ByteArray) : Option ByteArray :=
  let s := p.shape
  match p.format with
  | .pkcSkc =>
    let e := s.expand sk
    s.signWithDigest sk e.o e.p1 (s.sMat e (s.p1OPlusP2 e)) msg salt d
  | _ =>
    let o0 := skSeedBytes
    let o1 := o0 + s.oBytes
    let o2 := o1 + s.p1Bytes
    let o3 := o2 + s.p2Bytes
    s.signWithDigest (sk.extract 0 o0) (s.field.unpack (sk.extract o0 o1))
      (s.field.unpack (sk.extract o1 o2)) (s.field.unpack (sk.extract o2 o3)) msg salt d

/-- Signing is signing against the digest `SHAKE256(M ‖ salt)`. -/
theorem sign_eq_signDigest (sk msg salt : ByteArray) :
    p.sign sk msg salt = p.signDigest sk msg salt (p.shape.digest msg salt) := by
  unfold sign signDigest
  cases p.format <;> rfl

/-- No oracle answers are drawn for the empty second hash function. -/
instance sampleableEmpty (t : PEmpty) : SampleableType ([]ₒ.Range t) := t.elim

/-- The hash functions of the chosen-message game: the digest, and no other. -/
abbrev cmaHashSpec : OracleSpec (ByteArray ⊕ PEmpty) := (ByteArray →ₒ p.Digest) + []ₒ

/-- Key generation from a uniform secret seed. -/
noncomputable def keygen : ProbComp (ByteArray × ByteArray) := do
  let seed ← $ᵗ {b : ByteArray // b.size = skSeedBytes}
  pure (p.keygenFromSeed seed.val)

/-- The public key of `publicKey` is the one of `keygen`. -/
theorem publicKey_eq_map_keygen : p.publicKey = Prod.fst <$> p.keygen := by
  simp [publicKey, keygen]

/-- Salts: 16 bytes. -/
abbrev Salt : Type := {b : ByteArray // b.size = saltBytes}

/-- A digest query in the chosen-message game. -/
def digestQuery (x : ByteArray) : OracleComp (unifSpec + p.cmaHashSpec) p.Digest :=
  liftM ((unifSpec + p.cmaHashSpec).query (.inr (.inl x)))

/-- **Signing in the random-oracle model**: a uniform salt, the digest of `M ‖ salt`, the
reference's signing on it (empty if all 256 vinegar attempts fail). -/
noncomputable def signQ (sk msg : ByteArray) : OracleComp (unifSpec + p.cmaHashSpec) ByteArray := do
  let salt ← (liftM ($ᵗ Salt : ProbComp Salt) : OracleComp (unifSpec + p.cmaHashSpec) Salt)
  let d ← p.digestQuery (msg ++ salt.val)
  pure ((p.signDigest sk msg salt.val d.val).getD ByteArray.empty)

/-- **Verification in the random-oracle model**: against the digest of the message and the
signature's salt. -/
def verifyQ (pk msg sig : ByteArray) : OracleComp (unifSpec + p.cmaHashSpec) Bool := do
  let d ← p.digestQuery (p.shape.hashInput msg sig)
  pure (p.verifyDigest pk sig d.val)

/-- **The scheme in the random-oracle model.** -/
noncomputable def sigAlg :
    SignatureAlg (OracleComp (unifSpec + p.cmaHashSpec)) ByteArray ByteArray ByteArray
      ByteArray where
  keygen := liftM p.keygen
  sign _ sk msg := p.signQ sk msg
  verify := p.verifyQ

/-- Signature vectors: `n` elements, packed. -/
abbrev SigVector : Type := {b : ByteArray // b.size = p.shape.vecBytes p.shape.n}

/-- The digest a signature verifies against: the public map at its elements, packed (zeros if
that has the wrong length). -/
def imageDigest (pk sig : ByteArray) : p.Digest :=
  let s := p.shape
  let blocks : ByteArray × ByteArray × ByteArray := match p.format with
    | .classic => (pk.extract 0 s.p1Bytes, pk.extract s.p1Bytes (s.p1Bytes + s.p2Bytes),
        pk.extract (s.p1Bytes + s.p2Bytes) pk.size)
    | _ =>
      let stream := aesCtr (pk.extract 0 pkSeedBytes) (s.p1Bytes + s.p2Bytes)
      (stream.extract 0 s.p1Bytes, stream.extract s.p1Bytes (s.p1Bytes + s.p2Bytes),
        pk.extract pkSeedBytes pk.size)
  let y := s.field.pack (s.publicMap (s.field.unpack blocks.1) (s.field.unpack blocks.2.1)
    (s.field.unpack blocks.2.2) (s.field.unpack (sig.extract 0 (s.vecBytes s.n))))
  if h : y.size = s.vecBytes s.m then ⟨y, h⟩ else
    ⟨⟨Array.replicate (s.vecBytes s.m) 0⟩, by simp [ByteArray.size, s]⟩

/-- The oracles of the signing simulator: uniform sampling, the digest, and programming it. -/
abbrev simSpec : OracleSpec ((ℕ ⊕ ByteArray ⊕ PEmpty) ⊕ ((_ : ByteArray) × p.Digest)) :=
  SimSpec (ByteArray →ₒ p.Digest) []ₒ

/-- Uniform draws inside the simulator. -/
def simUnif : QueryImpl unifSpec (OracleComp p.simSpec) :=
  ⟨fun n => liftM (p.simSpec.query (.inl (.inl n)))⟩

/-- **The signing simulator**, from the public key alone: a uniform salt and signature vector,
and the digest of `M ‖ salt` programmed to the public map at the vector. -/
noncomputable def simSign (pk msg : ByteArray) : OracleComp p.simSpec ByteArray := do
  let salt ← simulateQ p.simUnif ($ᵗ Salt : ProbComp Salt)
  let x ← simulateQ p.simUnif ($ᵗ p.SigVector : ProbComp p.SigVector)
  let sig := x.val ++ salt.val
  liftM (p.simSpec.query (.inr ⟨msg ++ salt.val, p.imageDigest pk sig⟩))
  pure sig

/-- Verification against the no-message game's oracles. -/
def verifyR (pk msg sig : ByteArray) : OracleComp p.oracles Bool := do
  let d ← (liftM (p.oracles.query (.inr (p.shape.hashInput msg sig))) :
    OracleComp p.oracles p.Digest)
  pure (p.verifyDigest pk sig d.val)

/-- Verification in the chosen-message game is verification against the digest oracle alone,
lifted. -/
theorem verifyQ_eq_simulateQ_verifyR (pk msg sig : ByteArray) :
    p.verifyQ pk msg sig = simulateQ (liftLeft []ₒ) (p.verifyR pk msg sig) := by
  simp [verifyQ, verifyR, digestQuery, liftLeft]

/-- The forgery judge of the chosen-message game is the judge on `verifyR`, lifted. -/
theorem forgeryJudge_verifyQ :
    forgeryJudge p.verifyQ = fun pk a log =>
      simulateQ (liftLeft []ₒ) (forgeryJudge p.verifyR pk a log) := by
  funext pk a log
  simp [forgeryJudge, p.verifyQ_eq_simulateQ_verifyR]

/-- **The signing simulator assumption**, for the forger `main`: the chosen-message experiment
with the scheme's signer is won at most `ε` more often than the game with the programming
simulator `simSign`. This is an assumption, not a proved property: round-3 UOV redraws the
vinegar, not the salt, and no published proof shows that its signatures are close to the
simulator's. -/
def SimulatesSigner
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (ε : ENNReal) : Prop :=
  𝒟[cmaExperiment p.keygen p.verifyQ (realSigner p.sigAlg.sign) main] {true} ≤
    Pr{let b ← signerGame p.keygen (fun pk _ => progSigner (p.simSign pk)) main
        (forgeryJudge p.verifyQ)}[b = true] + ε

/-- The simulator's uniform draws, run by the forger, leave its state alone. -/
theorem mem_support_run_simUnif {β : Type} (oa : ProbComp β)
    (st : OverlayState (ByteArray →ₒ p.Digest) []ₒ × (ByteArray →ₒ p.Digest).QueryCache)
    {z} (hz : z ∈ support ((simulateQ overlaySimFlat (simulateQ p.simUnif oa)).run st)) :
    z.2 = st := by
  rw [← QueryImpl.simulateQ_compose] at hz
  refine simulateQ_run_preservesInv _ (fun st' => st' = st) ?_ oa st rfl z hz
  intro n st' hst' y hy
  simp only [QueryImpl.compose, simUnif, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map] at hy
  rw [mem_support_overlaySimFlat_unif n st' hy, hst']


/-- **The forger's invariant**: every programmed input is a signed message followed by a salt. -/
def OverlayInv (O : (ByteArray →ₒ p.Digest).QueryCache)
    (log : QueryLog (ByteArray →ₒ ByteArray)) : Prop :=
  ∀ t, O t ≠ none → ∃ msg ∈ log.map (·.1), ∃ salt : ByteArray,
    salt.size = saltBytes ∧ t = msg ++ salt

/-- **A signing query of the simulator keeps the forger's invariant**: it programs only the
message followed by its salt. -/
theorem overlayInv_of_mem_support_simSign (pk msg : ByteArray)
    (st : OverlayState (ByteArray →ₒ p.Digest) []ₒ)
    (log : QueryLog (ByteArray →ₒ ByteArray))
    (R : (ByteArray →ₒ p.Digest).QueryCache) (hinv : p.OverlayInv st.1 log) {z}
    (hz : z ∈ support ((simulateQ overlaySimFlat (p.simSign pk msg)).run (st, R))) :
    p.OverlayInv z.2.1.1 (log ++ [⟨msg, z.1⟩]) := by
  unfold simSign at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨salt, st₁⟩, h₁, ⟨x, st₂⟩, h₂, ⟨u, st₃⟩, h₃, hz⟩ := hz
  have e₁ := p.mem_support_run_simUnif _ _ h₁
  have e₂ := p.mem_support_run_simUnif _ _ h₂
  simp only at e₁ e₂
  subst e₁ e₂
  have e₃ := mem_support_overlaySimFlat_prog _ _ h₃
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  intro t ht
  simp only at e₃
  rw [e₃] at ht
  by_cases htt : t = msg ++ salt.val
  · exact ⟨msg, by simp, salt.val, salt.2, htt⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ htt] at ht
    obtain ⟨m, hm, sl, hsl, rfl⟩ := hinv t ht
    exact ⟨m, by simp only [List.map_append, List.mem_append]; exact .inl hm, sl, hsl, rfl⟩

/-- A signature that verifies has the signature's length. -/
theorem size_of_verifyDigest {pk sig d : ByteArray} (h : p.verifyDigest pk sig d = true) :
    sig.size = p.shape.vecBytes p.shape.n + saltBytes := by
  unfold verifyDigest Shape.verifyDigestWith at h
  by_contra hs
  split at h
  · exact absurd h (by simp)
  · split at h <;> simp [hs] at h

/-- **The judge against an overlay** asks only the forgery's hash input, and accepts only a
signature of the signature's length on a message never signed. -/
theorem of_mem_support_touchFlat_forgeryJudge (O : (ByteArray →ₒ p.Digest).QueryCache)
    (pk : ByteArray) (a : ByteArray × ByteArray) (log : QueryLog (ByteArray →ₒ ByteArray))
    (R : (ByteArray →ₒ p.Digest).QueryCache) {z}
    (hz : z ∈ support
      ((simulateQ (touchFlat O) (forgeryJudge p.verifyR pk a log)).run (∅, R))) :
    (∀ t, z.2.1 t ≠ none → t = p.shape.hashInput a.1 a.2) ∧
      (z.1 = true →
        a.1 ∉ log.map (·.1) ∧ a.2.size = p.shape.vecBytes p.shape.n + saltBytes) := by
  simp only [forgeryJudge, verifyR, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, ⟨w, h₁, rfl⟩, rfl⟩ := hz
  obtain ⟨-, -, hne, -⟩ := mem_support_touchFlat_hash O _ _ h₁
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · by_contra h
    exact ht (by rw [hne t h]; rfl)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    refine ⟨fun hm => ?_, p.size_of_verifyDigest hb.2⟩
    rw [@QueryLog.wasQueried_eq_decide_mem_map_fst _ _ (fun a b => Classical.propDecidable (a = b))]
      at hb
    simp [hm] at hb

/-- **The judge never accepts after asking a programmed input**: it asks only the forgery's hash
input, the message followed by the salt, and accepts only a message never signed, while every
programmed input is a signed message followed by a salt of the same length. -/
theorem prEvent_overlayJudged_bad_eq_zero
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) :
    Pr{let z ← p.keygen >>= fun x => (simulateQ (ByteArray →ₒ p.Digest).romImpl
        (overlayJudged (p.simSign x.1) (main x.1) (forgeryJudge p.verifyR x.1))).run ∅}[
        z.1.1.1 = true ∧ ∃ t, z.1.1.2 t ≠ none ∧ z.1.2.1.1 t ≠ none] = 0 := by
  refine le_antisymm (prEvent_bind_le_of_forall_le _ _ _ fun x => ?_) zero_le
  rw [run_overlayJudged]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  have hinv : p.OverlayInv y.1.2.1.1 y.1.2.2 :=
    inv_of_mem_support_overlayForger (p.simSign x.1) (main x.1)
      (fun O log _ => p.OverlayInv O log) (fun t h => by simp at h) (fun _ _ _ _ h _ => h)
      (fun msg s log R _ hI hz => p.overlayInv_of_mem_support_simSign x.1 msg s log R hI hz) hy
  rw [prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz hbad => ?_).trans (by simp)
  obtain ⟨hb, t, hT, hO⟩ := hbad
  obtain ⟨honly, hacc⟩ := p.of_mem_support_touchFlat_forgeryJudge _ _ _ _ _ hz
  obtain ⟨hnq, hsize⟩ := hacc hb
  obtain ⟨m, hm, sl, hsl, ht⟩ := hinv t hO
  rw [honly t hT] at ht
  have hm' := (append_inj_of_size_eq_right ht (by simp [hsize, hsl])).1
  exact hnq (hm' ▸ hm)

/-- **The no-message forger of a chosen-message forger**: the forger with the simulator run
against its own overlay of programmed digests. -/
noncomputable def overlayNmaForger
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (pk : ByteArray) : OracleComp p.oracles (ByteArray × ByteArray) :=
  (·.1) <$> overlayForger (p.simSign pk) (main pk)

/-- **The simulator's game, reduced to EUF-NMA.** With the programming simulator as signer, the
forgery judge accepts at most as often as the no-message forger `overlayNmaForger` forges. -/
theorem signerGame_simSign_le
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) :
    Pr{let b ← signerGame p.keygen (fun pk _ => progSigner (p.simSign pk)) main
        (forgeryJudge p.verifyQ)}[b = true] ≤
      Pr{let b ← p.nmaExperiment (p.overlayNmaForger main)}[b = true] := by
  -- The overlay hop; its bad event never happens; the judge accepts only when the verifier does.
  rw [p.forgeryJudge_verifyQ]
  refine (signerGame_progSigner_le p.keygen p.simSign main (forgeryJudge p.verifyR)).trans ?_
  rw [prEvent_overlayJudged_bad_eq_zero, add_zero]
  unfold nmaExperiment
  rw [publicKey_eq_map_keygen, bind_map_left]
  apply prEvent_bind_mono_of_forall_le
  intro x
  obtain ⟨pk, sk⟩ := x
  dsimp only
  set A := overlayForger (p.simSign pk) (main pk)
  have hL : (A >>= fun w => forgeryJudge p.verifyR pk w.1 w.2.2) =
      (fun z => (!(@QueryLog.wasQueried _ _ (fun a b => Classical.propDecidable (a = b))
          z.1.2.2 z.1.1.1) && z.2)) <$>
        (A >>= fun w => (fun v => (w, v)) <$> p.verifyR pk w.1.1 w.1.2) := by
    simp [forgeryJudge, map_bind]
  have hR : (do
      let z ← p.overlayNmaForger main pk
      let d ← (liftM (p.oracles.query (.inr (p.shape.hashInput z.1 z.2))) :
        OracleComp p.oracles p.Digest)
      pure (p.verifyDigest pk z.2 d.val)) =
      Prod.snd <$> (A >>= fun w => (fun v => (w, v)) <$> p.verifyR pk w.1.1 w.1.2) := by
    simp [overlayNmaForger, A, verifyR, map_bind]
  rw [hL, hR, simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    StateT.run_map, Functor.map_map, Functor.map_map, prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun z hz => ?_
  simp only [Bool.and_eq_true] at hz ⊢
  exact hz.2

/-- The simulator's uniform draws ask no digest. -/
theorem isQueryBoundP_simUnif {β : Type} (oa : ProbComp β) :
    IsQueryBoundP (simulateQ p.simUnif oa) (fun t => simGraphQuery (fun _ => true) t = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact (isQueryBoundP_query_bind_iff _ (.inl (.inl n)) _ _).2
      ⟨.inl (by simp [simGraphQuery, hashGraphQuery]), fun u => (ih u).mono (by split <;> simp)⟩

/-- **The simulator asks no digest**: it only draws and programs. -/
theorem isQueryBoundP_simSign (pk msg : ByteArray) :
    IsQueryBoundP (p.simSign pk msg) (fun t => simGraphQuery (fun _ => true) t = true) 0 := by
  unfold simSign
  refine isQueryBoundP_bind_le (n := 0) (m := 0) (p.isQueryBoundP_simUnif _) (fun _ _ =>
    isQueryBoundP_bind_le (n := 0) (m := 0) (p.isQueryBoundP_simUnif _) (fun _ _ =>
      isQueryBoundP_bind_le (n := 0) (m := 0)
        ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp [simGraphQuery] at h)
        (fun _ _ => by simp)
        le_rfl) le_rfl) le_rfl

/-- The no-message forger asks at most `qH` digests: the adversary's own. -/
theorem isQueryBoundP_overlayNmaForger
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) (pk : ByteArray) :
    (p.overlayNmaForger main pk).IsQueryBoundP (fun t => t.isRight = true) qH := by
  have h := isQueryBoundP_overlayForger (fun _ => true) (p.simSign pk) (main pk) (hH pk) (hS pk)
    (p.isQueryBoundP_simSign pk)
  unfold overlayNmaForger
  rw [map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (h.of_imp fun t ht => ?_) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)
  rcases t with n | t
  · simp at ht
  · rfl

/-- **EUF-CMA of UOV in the random-oracle model, under the signing simulator assumption.** For
a forger making at most `qS` signing and `qH` digest queries, whose game the programming
simulator matches up to `ε` (`SimulatesSigner`), the chosen-message advantage is at most
`qH + 1` times the probability that the named solver inverts the public map at a uniform digest,
plus `ε`. -/
theorem unforgeableAdvantage_le (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    {ε : ENNReal}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH)
    (hsim : p.SimulatesSigner adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] + ε := by
  -- The assumption swaps the signer for the simulator; the simulator's game is the no-message
  -- game of the overlay forger; the no-message bound gives the inversion.
  rw [unforgeableAdvantage_eq_cmaExperiment p.sigAlg p.keygen rfl adv]
  refine hsim.trans (add_le_add ((p.signerGame_simSign_le adv.main).trans ?_) le_rfl)
  exact p.prEvent_nmaExperiment_le qH _ (p.isQueryBoundP_overlayNmaForger adv.main hS hH)

end ParamSet

end UOV
