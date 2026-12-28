/-
  assay-uov - a Lean model of the UOV signature scheme
  SPDX-License-Identifier: MIT
-/

module
public import UOV.SaltEncoding
public import UOV.Unforgeable
public import Assay.RandomOracle.RetryAccept
import Mathlib.Algebra.CharP.Two

/-!
# Salted UOV

The UOV specification's Appendix A signs by fixing the vinegar vector and retrying salts until the
linear system for the oil part has a solution, then picks a uniform solution. This file models
that signer on the model's keys and bounds its chosen-message experiment with no simulator
assumption.

## Main results

- `publicMap_sigVec`: at `(x_v + O y, y)` the public map is `affVal`, affine in `y`
  (characteristic two, the key's `P₃` and `S`).
- `saltSign`, `saltSigAlg`: the salted signer as Assay's `retrySign` and the scheme with the
  model's key generation and verification (`ParamSet.verifyQ`).
- `measureETVDist_saltCore_le`: for an honest key, `K` salts are within `saltFailure` of a
  uniform signature vector and salt (Assay's `measureETVDist_retryCore_preimage_le`).
- `retrySim_saltDraw`: that ideal draw, read from the public key, is `simSign`.
- `unforgeableAdvantage_saltSigAlg_le`: EUF-CMA advantage ≤ `(qH + 1)` times the inversion
  experiment of the named solver, plus salt-collision terms, plus `qS · saltFailureAvg K`
  (`saltFailureAvg_le`: at most `(1 - 1/|Digest|)^K`).

The bound has no simulator assumption. It is for the salted signer of Appendix A, not for the
round-3 signer that the known-answer tests check (`Unforgeable.lean`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Multivariate Matrix VCVio.Algorithms Assay.Kat.Bytes

namespace Shape

variable (s : Shape)

/-- **The signature vector** `(x_v + O y, y)` of a vinegar vector `x_v` and an oil part `y`, as
`n` elements. -/
noncomputable def sigVec (O : Matrix (Fin s.v) (Fin s.m) s.field.K) (xv : Fin s.v → s.field.K)
    (y : Fin s.m → s.field.K) : Fin s.n → s.field.K :=
  fun i => if h : i.val < s.v then (xv + O *ᵥ y) ⟨i.val, h⟩ else
    y ⟨i.val - s.v, by have := i.isLt; have hv : s.v = s.n - s.m := rfl; omega⟩

/-- **Signature vectors are all vectors**: `(x_v, y) ↦ (x_v + O y, y)` is a bijection onto the
vectors of `n = v + m` elements. -/
theorem sigVec_bijective (hmn : s.m ≤ s.n) (O : Matrix (Fin s.v) (Fin s.m) s.field.K) :
    Function.Bijective (Function.uncurry (s.sigVec O)) := by
  have hn : s.v + s.m = s.n := by unfold Shape.v; omega
  -- Inverse: read `y` off the last `m` entries, then `x_v` as the first `v` minus `O y`.
  let yOf : (Fin s.n → s.field.K) → Fin s.m → s.field.K :=
    fun w j => w ⟨s.v + j, by omega⟩
  let inv : (Fin s.n → s.field.K) → (Fin s.v → s.field.K) × (Fin s.m → s.field.K) :=
    fun w => (fun i => w ⟨i, by omega⟩ - (O *ᵥ yOf w) i, yOf w)
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun ⟨xv, y⟩ => ?_, fun w => ?_⟩
  · have hy : yOf (s.sigVec O xv y) = y := by
      funext j
      simp only [yOf, sigVec]
      rw [dite_eq_right_of_eq_false (eq_false (by simp))]
      congr 1; exact Fin.ext (by simp)
    simp only [inv, Function.uncurry_apply_pair, hy, Prod.mk.injEq, and_true]
    funext i
    simp [sigVec, i.isLt]
  · funext i
    simp only [inv, Function.uncurry_apply_pair, sigVec]
    by_cases h : i.val < s.v
    · rw [dite_eq_left_of_eq_true (eq_true h)]; simp
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp only [yOf]
      congr 1; exact Fin.ext (by simp; omega)

/-- **The affine value at a signature**: `x_vᵀ P₁ₖ x_v + x_vᵀ Sₖ y` for each output `k`,
with the key's `O`, `P₁` and `P₂`. -/
noncomputable def affVal (e : Expanded) (xv : Fin s.v → s.field.K) (y : Fin s.m → s.field.K) :
    Fin s.m → s.field.K :=
  fun k => xv ⬝ᵥ (s.p1Mat e.p1 k *ᵥ xv) +
    xv ⬝ᵥ (signMatrix (s.oMat e.o) (s.p1Mat e.p1) (s.rectMat e.p2) k *ᵥ y)

/-- **The public map at a signature vector is affine in its oil part** (`affVal`): the bytes
`publicMap` returns at the packed signature vector are those of `affVal`. -/
theorem publicMap_sigVec (hmn : s.m ≤ s.n) (hn : s.field = .gf16 → s.n % 2 = 0) (e : Expanded)
    (hp2s : e.p2.size = s.v * s.m * s.m) (xv : Fin s.v → s.field.K) (y : Fin s.m → s.field.K) :
    s.publicMap e.p1 e.p2 (s.p3 e (s.p1OPlusP2 e))
        (s.field.unpack (s.vecEquiv s.n hn (s.sigVec (s.oMat e.o) xv y)).val) =
      s.field.elems (s.affVal e xv y) := by
  set x := s.field.unpack (s.vecEquiv s.n hn (s.sigVec (s.oMat e.o) xv y)).val
  have hx := s.vecOf_unpack_vecEquiv s.n hn (s.sigVec (s.oMat e.o) xv y)
  have hvn : s.v + s.m = s.n := by unfold Shape.v; omega
  have ha : s.vecOf x 0 s.v = xv + s.oMat e.o *ᵥ y := by
    funext i
    have := congrFun hx ⟨i.val, by omega⟩
    simp only [vecOf, Nat.zero_add, sigVec, i.isLt, dite_true] at this ⊢
    exact this
  have hb : s.vecOf x s.v s.m = y := by
    funext j
    have := congrFun hx ⟨s.v + j.val, by omega⟩
    simp only [vecOf, Nat.zero_add, sigVec] at this ⊢
    rw [this, dite_eq_right_of_eq_false (eq_false (by simp))]
    congr 1; exact Fin.ext (by simp)
  have hR := s.sizedReduced_publicMap e.p1 e.p2 (s.p3 e (s.p1OPlusP2 e)) x
  refine s.field.eq_of_val_eq (by rw [hR.1, Field.size_elems]) hR.2 (s.field.reduced_elems _)
    fun j hj => ?_
  rw [hR.1] at hj
  rw [val_publicMap s _ _ _ _ ⟨j, hj⟩, ha, hb, p3Mat_p3 _ _ hp2s,
    s.field.getElem!_elems _ ⟨j, hj⟩, Field.val_toByte]
  refine eval_signature_blocks_eq (s.oMat e.o) (s.p1Mat e.p1) (s.rectMat e.p2) xv y
    (s.affVal e xv y) (fun k => ?_) ⟨j, hj⟩
  simp only [affVal]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- The sizes the shapes of the specification satisfy, unpacked. -/
structure ShapeFacts : Prop where
  /-- `m ≤ n`. -/
  hmn : p.shape.m ≤ p.shape.n
  /-- Over `GF(16)`, `v` and `m` are even. -/
  hev : p.shape.field = .gf16 → p.shape.v % 2 = 0 ∧ p.shape.m % 2 = 0
  /-- `P₂` has `v m m` elements. -/
  hp2u : (match p.shape.field with | .gf16 => 2 * p.shape.p2Bytes | .gf256 => p.shape.p2Bytes) =
    p.shape.v * p.shape.m * p.shape.m
  /-- The packed size of `P₃`. -/
  hp3p : (match p.shape.field with
      | .gf16 => triangle p.shape.m * p.shape.m / 2 | .gf256 => triangle p.shape.m * p.shape.m) =
    p.shape.p3Bytes
  /-- The expanded public key is `P₁`, `P₂` and `P₃`. -/
  hpk : p.shape.p1Bytes + p.shape.p2Bytes + p.shape.p3Bytes = p.shape.expandedPublicKeyBytes

/-- Every parameter set of the specification has these sizes. -/
theorem shapeFacts_of_mem (hp : p ∈ allParamSets) : p.ShapeFacts := by
  have hfit := Shape.sizesFit_of_mem p hp
  simp only [Shape.sizesFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hfit
  obtain ⟨⟨⟨⟨⟨hmn, hev⟩, hp2u⟩, -⟩, hp3p⟩, hpk⟩ := hfit
  exact ⟨hmn, fun h => hev.resolve_left (not_not.mpr h), hp2u, hp3p, hpk⟩

/-- **The digest a signature of an honest key verifies against**: the public map of the key's
expansion at the signature's elements, packed. -/
theorem val_imageDigest_keygenFromSeed (hf : p.ShapeFacts) (seed x rest : ByteArray)
    (hx : x.size = p.shape.vecBytes p.shape.n) :
    (p.imageDigest (p.keygenFromSeed seed).1 (x ++ rest)).val =
      p.shape.field.pack (p.shape.publicMap (p.shape.expand seed).p1 (p.shape.expand seed).p2
        (p.shape.p3 (p.shape.expand seed) (p.shape.p1OPlusP2 (p.shape.expand seed)))
        (p.shape.field.unpack x)) := by
  obtain ⟨hmn, hev, hp2u, hp3p, hpk⟩ := hf
  unfold imageDigest keygenFromSeed
  dsimp only
  set s := p.shape with hs
  set e := s.expand seed with he
  set T := s.p1OPlusP2 e
  set p3 := s.p3 e T with hp3def
  have hstream : (aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).size = s.p1Bytes + s.p2Bytes :=
    Rijndael.size_ctrKeystream _ _ _ _ (by decide)
  have hp1B : e.p1Bytes.size = s.p1Bytes := by
    change ((aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).extract 0 s.p1Bytes).size = _
    rw [ByteArray.size_extract, hstream]; omega
  have hp2B : e.p2Bytes.size = s.p2Bytes := by
    change ((aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).extract s.p1Bytes
      (s.p1Bytes + s.p2Bytes)).size = _
    rw [ByteArray.size_extract, hstream]; omega
  have hpkS : e.pkSeed.size = pkSeedBytes := by
    change ((Keccak.shake256 seed (pkSeedBytes + s.oBytes)).extract 0 pkSeedBytes).size = _
    rw [ByteArray.size_extract, Keccak.shake256_size]; omega
  have hp2s : e.p2.size = s.v * s.m * s.m := by
    change (s.field.unpack e.p2Bytes).size = _
    rw [Field.size_unpack, hp2B]; exact hp2u
  have hp3R := s.sizedReduced_p3 e T
  have hp3size : (s.field.pack p3).size = s.p3Bytes := by
    rw [Field.size_pack, hp3R.1]; exact hp3p
  have hp3 : s.field.unpack (s.field.pack p3) = p3 := by
    refine s.field.unpack_pack _ hp3R.2 fun h => ?_
    rw [hp3R.1, Nat.mul_mod, (hev h).2, Nat.mul_zero, Nat.zero_mod]
  have hxe : (x ++ rest).extract 0 (s.vecBytes s.n) = x :=
    ByteArray.extract_append_eq_left hx.symm
  have hyR := s.sizedReduced_publicMap e.p1 e.p2 p3 (s.field.unpack x)
  have hysize : (s.field.pack (s.publicMap e.p1 e.p2 p3 (s.field.unpack x))).size =
      s.vecBytes s.m := by
    rw [Field.size_pack, hyR.1]; unfold Shape.vecBytes; cases s.field <;> rfl
  have hblocks : ∀ b1 b2 b3 : ByteArray, b1 = e.p1Bytes → b2 = e.p2Bytes →
      b3 = s.field.pack p3 →
      s.field.pack (s.publicMap (s.field.unpack b1) (s.field.unpack b2) (s.field.unpack b3)
        (s.field.unpack x)) = s.field.pack (s.publicMap e.p1 e.p2 p3 (s.field.unpack x)) := by
    intro b1 b2 b3 h1 h2 h3
    rw [h1, h2, h3, hp3]; rfl
  have key : ∀ a : ByteArray, a = s.field.pack (s.publicMap e.p1 e.p2 p3 (s.field.unpack x)) →
      ((if h : a.size = s.vecBytes s.m then (⟨a, h⟩ : p.Digest) else
        ⟨⟨Array.replicate (s.vecBytes s.m) 0⟩, by simp [ByteArray.size, hs]⟩) :
          p.Digest).val =
        s.field.pack (s.publicMap e.p1 e.p2 p3 (s.field.unpack x)) := by
    rintro a rfl; simp [hysize]
  cases p.format <;> simp only [← hs, hxe] <;> refine key _ ?_
  · exact hblocks _ _ _
      (by rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hp1B]; omega),
        extract_prefix_of_size _ _ hp1B])
      (extract_append_append_mid _ _ _ hp1B.symm (by rw [hp1B, hp2B]))
      (ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append, hp1B, hp2B])
        (by simp only [ByteArray.size_append, hp1B, hp2B, hp3size]))
  all_goals
    rw [extract_prefix_of_size _ _ hpkS]
    exact hblocks _ _ _ rfl rfl
      (ByteArray.extract_append_eq_right hpkS.symm
        (by simp only [ByteArray.size_append, hpkS, hp3size]))

/-! ## The salted signer -/

open Assay.RandomOracle

/-- The secret seed at the front of every secret key format. -/
def seedOf (sk : ByteArray) : ByteArray := sk.extract 0 skSeedBytes

/-- The key expansion of the secret key's seed. -/
def expOf (sk : ByteArray) : Expanded := p.shape.expand (seedOf sk)

/-- **The digest an oil part reaches**, with the vinegar `xv` fixed: the packed affine value. -/
noncomputable def oilDigest (sk : ByteArray) (xv : Fin p.shape.v → p.shape.field.K)
    (y : Fin p.shape.m → p.shape.field.K) : p.Digest :=
  p.shape.packVec (p.shape.affVal (p.expOf sk) xv y)

/-- The packed signature vector `(x_v + O y, y)`. -/
noncomputable def oilSignature (sk : ByteArray) (xv : Fin p.shape.v → p.shape.field.K)
    (y : Fin p.shape.m → p.shape.field.K) : p.SigVector :=
  p.shape.packVec (p.shape.sigVec (p.shape.oMat (p.expOf sk).o) xv y)

/-- Every secret key format starts with the seed. -/
theorem seedOf_keygenFromSeed (seed : ByteArray) (hseed : seed.size = skSeedBytes) :
    seedOf (p.keygenFromSeed seed).2 = seed := by
  unfold seedOf keygenFromSeed
  dsimp only
  cases p.format <;> dsimp only
  case pkcSkc => rw [← hseed, ByteArray.extract_zero_size]
  all_goals
    rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed]; omega),
      extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed]; omega),
      extract_prefix_of_size _ _ hseed]

/-- The expansion's `P₂` has `v m m` elements. -/
theorem size_p2_expand (hf : p.ShapeFacts) (seed : ByteArray) :
    (p.shape.expand seed).p2.size = p.shape.v * p.shape.m * p.shape.m := by
  set s := p.shape
  have hstream : (aesCtr (s.expand seed).pkSeed (s.p1Bytes + s.p2Bytes)).size =
      s.p1Bytes + s.p2Bytes :=
    Rijndael.size_ctrKeystream _ _ _ _ (by decide)
  have hp2B : (s.expand seed).p2Bytes.size = s.p2Bytes := by
    change ((aesCtr (s.expand seed).pkSeed (s.p1Bytes + s.p2Bytes)).extract s.p1Bytes
      (s.p1Bytes + s.p2Bytes)).size = _
    rw [ByteArray.size_extract, hstream]; omega
  change (s.field.unpack (s.expand seed).p2Bytes).size = _
  rw [Field.size_unpack, hp2B]; exact hf.hp2u

/-- Signature vectors have an even length over `GF(16)`. -/
theorem even_n (hf : p.ShapeFacts) : p.shape.field = .gf16 → p.shape.n % 2 = 0 := fun h => by
  have := hf.hev h; have := hf.hmn
  have : p.shape.v = p.shape.n - p.shape.m := rfl
  omega

/-- **The digest an oil part reaches is the one its signature verifies against**, for honest
keys and any salt. -/
theorem oilDigest_eq_imageDigest (hf : p.ShapeFacts) (seed : ByteArray)
    (hseed : seed.size = skSeedBytes) (xv : Fin p.shape.v → p.shape.field.K)
    (y : Fin p.shape.m → p.shape.field.K) (rest : ByteArray) :
    p.oilDigest (p.keygenFromSeed seed).2 xv y =
      p.imageDigest (p.keygenFromSeed seed).1
        ((p.oilSignature (p.keygenFromSeed seed).2 xv y).val ++ rest) := by
  refine Subtype.ext ?_
  rw [p.val_imageDigest_keygenFromSeed hf seed _ rest (p.oilSignature _ xv y).2]
  simp only [oilDigest, oilSignature, expOf, p.seedOf_keygenFromSeed seed hseed]
  rw [← p.shape.vecEquiv_apply p.shape.n (p.even_n hf),
    p.shape.publicMap_sigVec hf.hmn (p.even_n hf) _ (p.size_p2_expand hf seed)]
  rfl

/-- With the vinegar fixed, the linear part of the affine value: `y ↦ (x_vᵀ Sₖ y)ₖ`. -/
noncomputable def oilLinear (e : Expanded) (xv : Fin p.shape.v → p.shape.field.K) :
    (Fin p.shape.m → p.shape.field.K) →+ (Fin p.shape.m → p.shape.field.K) where
  toFun y k :=
    xv ⬝ᵥ (signMatrix (p.shape.oMat e.o) (p.shape.p1Mat e.p1) (p.shape.rectMat e.p2) k *ᵥ y)
  map_zero' := by funext k; simp
  map_add' y z := by funext k; simp [mulVec_add, dotProduct_add]

/-- **Oil parts reaching a digest are as many as the linear part's kernel.** -/
theorem card_filter_oilDigest (hf : p.ShapeFacts) (sk : ByteArray)
    (xv : Fin p.shape.v → p.shape.field.K) (y : Fin p.shape.m → p.shape.field.K) :
    (Finset.univ.filter fun y' => p.oilDigest sk xv y' = p.oilDigest sk xv y).card =
      (Finset.univ.filter fun z => p.oilLinear (p.expOf sk) xv z = 0).card := by
  classical
  have h : p.oilDigest sk xv = fun y => p.shape.packVec
      ((fun k => xv ⬝ᵥ (p.shape.p1Mat (p.expOf sk).p1 k *ᵥ xv)) +
        p.oilLinear (p.expOf sk) xv y) := rfl
  rw [h]
  convert card_filter_affine_eq (p.oilLinear (p.expOf sk) xv) _ p.shape.packVec
    (p.shape.packVec_injective p.shape.m fun h => (hf.hev h).2) y

/-- Signature vectors drawn as a vinegar vector and an oil part are uniform. -/
theorem oilSignature_bijective (hf : p.ShapeFacts) (sk : ByteArray) :
    Function.Bijective (Function.uncurry (p.oilSignature sk)) :=
  ((p.shape.vecEquiv p.shape.n (p.even_n hf)).bijective.comp
    (p.shape.sigVec_bijective hf.hmn _) :)

/-- **One salted attempt**: on the digest `t`, a uniform oil part `y` reaching it, if there is
one, gives the signature vector. -/
noncomputable def saltAttempt (sk : ByteArray) (xv : Fin p.shape.v → p.shape.field.K) :
    p.Digest → Option (ProbComp p.SigVector) :=
  preimageAttempt (p.oilDigest sk xv) (p.oilSignature sk xv)

/-- **Salted signing** (the specification's Appendix A): a uniform vinegar vector, then up to `K`
salts until the digest of `M ‖ salt` has an oil part, a uniform one; the signature is the
vector and the salt (empty if all `K` salts fail). -/
noncomputable def saltSign (K : ℕ) (sk msg : ByteArray) :
    OracleComp (unifSpec + p.cmaHashSpec) ByteArray :=
  retrySign (k := saltBytes) (R := p.Digest) (hs₂ := []ₒ)
    ($ᵗ (Fin p.shape.v → p.shape.field.K)) (p.saltAttempt sk) (fun x ρ => x.val ++ ρ.val)
    ByteArray.empty K msg

/-- **Salted UOV in the random-oracle model**: the model's keys and verification, salted
signing with at most `K` salts. -/
noncomputable def saltSigAlg (K : ℕ) :
    SignatureAlg (OracleComp (unifSpec + p.cmaHashSpec)) ByteArray ByteArray ByteArray
      ByteArray where
  keygen := liftM p.keygen
  sign _ sk msg := p.saltSign K sk msg
  verify := p.verifyQ

/-! ## The salted signer against the simulator -/

/-- **The simulator's draw**: a uniform salt and signature vector, and the digest to program,
from the public key alone. -/
noncomputable def saltDraw (pk msg : ByteArray) :
    ProbComp (ByteArray × Option (ByteArray × p.Digest)) := do
  let salt ← ($ᵗ Salt : ProbComp Salt)
  let x ← ($ᵗ p.SigVector : ProbComp p.SigVector)
  pure (x.val ++ salt.val, some (msg ++ salt.val, p.imageDigest pk (x.val ++ salt.val)))

/-- **The chance that `K` salts all fail**, averaged over the vinegar vector: the share of
digests that no oil part reaches, to the power `K`. -/
noncomputable def saltFailure (sk : ByteArray) (K : ℕ) : ENNReal :=
  ∑' xv, Pr{let z ← ($ᵗ (Fin p.shape.v → p.shape.field.K) : ProbComp _)}[z = xv] *
    ((Finset.univ.filter fun t => t ∉ Finset.univ.image (p.oilDigest sk xv)).card /
      (Fintype.card p.Digest : ENNReal)) ^ K

/-- **The salted signer's core is within `saltFailure` of the simulator's draw**, for honest
keys: an accepted attempt is a uniform vinegar vector and oil part, so a uniform signature
vector, with the digest it verifies against. -/
theorem measureETVDist_saltCore_le (hf : p.ShapeFacts) (seed : ByteArray)
    (hseed : seed.size = skSeedBytes) (K : ℕ) (msg : ByteArray) :
    letI : MeasurableSpace (ByteArray × Option (ByteArray × p.Digest)) := ⊤
    measureETVDist ((fun z => (z.1, z.2.2)) <$>
        retryCore (k := saltBytes) ($ᵗ (Fin p.shape.v → p.shape.field.K))
          (p.saltAttempt (p.keygenFromSeed seed).2) (fun x ρ => x.val ++ ρ.val) ByteArray.empty
          K msg)
        (p.saltDraw (p.keygenFromSeed seed).1 msg) ≤
      p.saltFailure (p.keygenFromSeed seed).2 K := by
  let _ : MeasurableSpace (ByteArray × Option (ByteArray × p.Digest)) := ⊤
  set pk := (p.keygenFromSeed seed).1
  set sk := (p.keygenFromSeed seed).2
  -- Proof strategy: the generic bound against drawing an accepted attempt directly, which is
  -- the simulator's draw in distribution.
  have hgen := measureETVDist_retryCore_preimage_le (k := saltBytes)
    ($ᵗ (Fin p.shape.v → p.shape.field.K)) (p.oilDigest sk) (p.oilSignature sk)
    (fun xv => (Finset.univ.filter fun z => p.oilLinear (p.expOf sk) xv z = 0).card)
    (p.card_filter_oilDigest hf sk) (fun x ρ => x.val ++ ρ.val) ByteArray.empty K msg
  have hB : (($ᵗ (Fin p.shape.v → p.shape.field.K) : ProbComp _) >>= fun xv =>
      acceptedDraw (k := saltBytes)
        ((fun y => (p.oilSignature sk xv y, p.oilDigest sk xv y)) <$>
          ($ᵗ (Fin p.shape.m → p.shape.field.K) : ProbComp _)) (fun x ρ => x.val ++ ρ.val)
          msg) =ᵈ
      p.saltDraw pk msg := by
    set G : Salt → p.SigVector → ByteArray × Option (ByteArray × p.Digest) := fun ρ x =>
      (x.val ++ ρ.val, some (msg ++ ρ.val, p.imageDigest pk (x.val ++ ρ.val)))
    have h1 : (($ᵗ (Fin p.shape.v → p.shape.field.K) : ProbComp _) >>= fun xv =>
        acceptedDraw (k := saltBytes)
          ((fun y => (p.oilSignature sk xv y, p.oilDigest sk xv y)) <$>
            ($ᵗ (Fin p.shape.m → p.shape.field.K) : ProbComp _)) (fun x ρ => x.val ++ ρ.val)
            msg) =
        (do
          let xv ← ($ᵗ (Fin p.shape.v → p.shape.field.K) : ProbComp _)
          let ρ ← ($ᵗ Salt : ProbComp Salt)
          let y ← ($ᵗ (Fin p.shape.m → p.shape.field.K) : ProbComp _)
          pure (G ρ (p.oilSignature sk xv y))) := by
      refine bind_congr fun xv => ?_
      simp only [acceptedDraw, bind_map_left]
      refine bind_congr fun ρ => bind_congr fun y => ?_
      have h := p.oilDigest_eq_imageDigest hf seed hseed xv y ρ.val
      change p.oilDigest sk xv y = p.imageDigest pk _ at h
      simp only [G, h]
      rfl
    rw [h1]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun ρ => ?_
    have hpair := SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (p.oilSignature_bijective hf sk)
    have := EvalDistEq.bind_left hpair fun x => (pure (G ρ x) : ProbComp _)
    simpa only [bind_assoc, pure_bind] using this
  rw [← measureETVDist_congr_right_of_evalDistEq _ hB]
  exact hgen

/-- **The retrying signer's simulator is the signing simulator** `simSign`. -/
theorem retrySim_saltDraw (pk : ByteArray) :
    retrySim (hs₂ := []ₒ) (p.saltDraw pk) = p.simSign pk := by
  funext msg
  simp only [retrySim, saltDraw, simSign, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- The secret seeds of key generation. -/
abbrev Seed : Type := {b : ByteArray // b.size = skSeedBytes}

/-- **The chance that `K` salts all fail**, averaged over key generation. -/
noncomputable def saltFailureAvg (K : ℕ) : ENNReal :=
  ∑' seed : Seed, Pr{let z ← ($ᵗ Seed : ProbComp Seed)}[z = seed] *
    p.saltFailure (p.keygenFromSeed seed.val).2 K

/-- **Every key's failure chance vanishes as `K` grows**: some digest is always reached, so each
salt fails with chance at most `1 - 1 / |digests|`. -/
theorem saltFailure_le (sk : ByteArray) (K : ℕ) :
    p.saltFailure sk K ≤
      (((Fintype.card p.Digest - 1 : ℕ) : ENNReal) / Fintype.card p.Digest) ^ K := by
  classical
  unfold saltFailure
  refine (tsum_le_tsum (g := fun xv =>
    Pr{let z ← ($ᵗ (Fin p.shape.v → p.shape.field.K) : ProbComp _)}[z = xv] *
      (((Fintype.card p.Digest - 1 : ℕ) : ENNReal) / Fintype.card p.Digest) ^ K)
    fun xv => mul_le_mul_right (pow_le_pow_left₀ zero_le
      (ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _) K) _).trans_eq ?_
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have : 1 ≤ (Finset.univ.image (p.oilDigest sk xv)).card :=
      Finset.card_pos.2 ⟨p.oilDigest sk xv 0, by simp⟩
    simp only [Finset.card_univ, Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  · rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- The averaged failure chance is at most `(1 - 1 / |digests|)^K`. -/
theorem saltFailureAvg_le (K : ℕ) :
    p.saltFailureAvg K ≤
      (((Fintype.card p.Digest - 1 : ℕ) : ENNReal) / Fintype.card p.Digest) ^ K :=
  (tsum_le_tsum fun seed => mul_le_mul_right (p.saltFailure_le _ K) _).trans_eq
    (by rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul])

/-- Verification asks one digest. -/
theorem isQueryBoundP_verifyQ (pk msg sig : ByteArray) :
    (p.verifyQ pk msg sig).IsQueryBoundP (fun t => t.isRight = true) 1 := by
  unfold verifyQ digestQuery
  rw [OracleComp.isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.one_pos, fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩

/-- A Boolean computation's mass at `true` is the probability of `true`. -/
theorem evalDist_true_eq_prEvent (mx : ProbComp Bool) :
    𝒟[mx] {true} = Pr{let b ← mx}[b = true] := by
  rw [prEvent_eq_evalDist_of_discrete]; rfl

/-- **The salted signer against the signing simulator**, with no assumption: for a forger
making at most `qS` signing and `qH` digest queries, the chosen-message experiment with salted
signing (at most `K` salts) is won at most as often as the game with the programming simulator
`simSign`, plus the salt-collision terms and `qS` times the averaged chance that `K` salts fail
(`saltFailureAvg`). -/
theorem cmaExperiment_saltSign_le (hp : p ∈ allParamSets) (K : ℕ)
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    𝒟[cmaExperiment p.keygen p.verifyQ (realSigner (p.saltSigAlg K).sign) main] {true} ≤
      Pr{let b ← signerGame p.keygen (fun pk _ => progSigner (p.simSign pk)) main
          (forgeryJudge p.verifyQ)}[b = true] +
        ((qS * (K.choose 2 / Fintype.card Salt) +
          (qS * qH + qS.choose 2 * K) * (K / Fintype.card Salt)) +
        qS * (K * ((qH + 1 + qS) / Fintype.card Salt))) + qS * p.saltFailureAvg K := by
  have hf := p.shapeFacts_of_mem hp
  -- Proof strategy: per key, the salt-retry hop with `δ = saltFailure` of that key; the
  -- simulator of the retrying signer is `simSign`; average over the secret seed.
  set C : ENNReal := (qS * (K.choose 2 / Fintype.card Salt) +
    (qS * qH + qS.choose 2 * K) * (K / Fintype.card Salt)) +
    qS * (K * ((qH + 1 + qS) / Fintype.card Salt))
  have hkey : ∀ seed : Seed,
      𝒟[cmaExperiment (pure (p.keygenFromSeed seed.val)) p.verifyQ
        (realSigner (p.saltSigAlg K).sign) main] {true} ≤
      𝒟[cmaExperiment (pure (p.keygenFromSeed seed.val)) p.verifyQ
        (fun pk _ => progSigner (p.simSign pk)) main] {true} +
        C + qS * p.saltFailure (p.keygenFromSeed seed.val).2 K := by
    intro seed
    have h := cmaExperiment_retrySign_le (k := saltBytes) (K := K) (R := p.Digest) (hs₂ := []ₒ)
      (pure (p.keygenFromSeed seed.val)) p.verifyQ
      (fun _ _ => ($ᵗ (Fin p.shape.v → p.shape.field.K)))
      (fun _ sk => p.saltAttempt sk) (fun x ρ => x.val ++ ρ.val) ByteArray.empty p.saltDraw
      (δ := p.saltFailure (p.keygenFromSeed seed.val).2 K)
      (fun pk sk hk msg => by
        simp only [support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact p.measureETVDist_saltCore_le hf seed.val seed.2 K msg)
      main hS hH (p.isQueryBoundP_verifyQ)
    simp only [p.retrySim_saltDraw, Nat.cast_one] at h
    refine h.trans_eq ?_
    simp only [C, add_assoc]
  have hsplit : ∀ signer : ByteArray → ByteArray → ByteArray → p.cmaHashSpec.QueryCache →
      ProbComp (ByteArray × p.cmaHashSpec.QueryCache),
      cmaExperiment p.keygen p.verifyQ signer main = (($ᵗ Seed : ProbComp Seed) >>= fun seed =>
        cmaExperiment (pure (p.keygenFromSeed seed.val)) p.verifyQ signer main) := by
    intro signer
    simp [cmaExperiment, keygen]
  rw [← cmaExperiment_eq_signerGame, evalDist_true_eq_prEvent, hsplit, hsplit,
    OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  set w : Seed → ENNReal := fun seed => Pr{let z ← ($ᵗ Seed : ProbComp Seed)}[z = seed]
  set realG : Seed → ProbComp Bool := fun seed => cmaExperiment (pure (p.keygenFromSeed seed.val))
    p.verifyQ (realSigner (p.saltSigAlg K).sign) main
  set simG : Seed → ProbComp Bool := fun seed => cmaExperiment (pure (p.keygenFromSeed seed.val))
    p.verifyQ (fun pk _ => progSigner (p.simSign pk)) main
  calc ∑' seed, w seed * Pr{let b ← realG seed}[b = true]
      ≤ ∑' seed, w seed * (Pr{let b ← simG seed}[b = true] + C +
            qS * p.saltFailure (p.keygenFromSeed seed.val).2 K) := by
        refine tsum_le_tsum fun seed => mul_le_mul_right ?_ _
        have := hkey seed
        rwa [evalDist_true_eq_prEvent, evalDist_true_eq_prEvent] at this
    _ = _ := by
        simp only [mul_add, tsum_add]
        rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul, saltFailureAvg]
        simp only [mul_left_comm (w _) (qS : ENNReal), ENNReal.tsum_mul_left, w]
        rfl

/-- **EUF-CMA of salted UOV in the random-oracle model, with no simulator assumption.** For a
forger making at most `qS` signing and `qH` digest queries against salted signing with at most
`K` salts, the chosen-message advantage is at most `qH + 1` times the probability that the named
solver inverts the public map at a uniform digest, plus the salt-collision terms and `qS` times
the chance, averaged over keys and vinegar vectors, that `K` salts all fail
(`saltFailureAvg`). -/
theorem unforgeableAdvantage_saltSigAlg_le (hp : p ∈ allParamSets) (K : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (p.saltSigAlg K)) {qS qH : ℕ}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        ((qS * (K.choose 2 / Fintype.card Salt) +
          (qS * qH + qS.choose 2 * K) * (K / Fintype.card Salt)) +
        qS * (K * ((qH + 1 + qS) / Fintype.card Salt))) + qS * p.saltFailureAvg K := by
  -- The salted signer is close to the simulator per key; the simulator's game is the no-message
  -- game of the overlay forger; the no-message bound gives the inversion.
  rw [unforgeableAdvantage_eq_cmaExperiment (p.saltSigAlg K) p.keygen rfl adv]
  refine (p.cmaExperiment_saltSign_le hp K adv.main hS hH).trans
    (add_le_add (add_le_add ((p.signerGame_simSign_le adv.main).trans ?_) le_rfl) le_rfl)
  exact p.prEvent_nmaExperiment_le qH _ (p.isQueryBoundP_overlayNmaForger adv.main hS hH)

end ParamSet

end UOV
