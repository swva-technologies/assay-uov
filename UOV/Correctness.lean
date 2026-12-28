/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.KeyGenModel
public import UOV.Packing
public import Assay.Kat.Bytes
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Honest signatures verify (proofs)

The checked solution `x` of the signing system gives a signature `(x_v + O x, x)` at which the
public map takes the target value (`val_publicMap_signatureVector`, through
`Assay.Multivariate.eval_signature_eq`); the bytes then match, because every array involved is
reduced (`Packing`). So a signature of the executable signer passes the executable verifier
(`Shape.verifyWith_signWith`, `ParamSet.verify_sign`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Multivariate Matrix VCVio.Algorithms Assay.Kat.Bytes


/-- A concatenation of reduced arrays is reduced. -/
theorem Field.reduced_append (f : Field) {a b : ByteArray} (ha : f.Reduced a)
    (hb : f.Reduced b) : f.Reduced (a ++ b) := by
  intro j
  by_cases h : j < a.size
  · rw [getElem!_append_of_lt h]; exact ha j
  · have := getElem!_append_size_add a b (j - a.size)
    rw [show a.size + (j - a.size) = j by omega] at this
    rw [this]; exact hb _

/-- Arrays of equal size, reduced, with equal values are equal. -/
theorem Field.eq_of_val_eq (f : Field) {a b : ByteArray} (hs : a.size = b.size)
    (ha : f.Reduced a) (hb : f.Reduced b) (h : ∀ j < a.size, f.val a[j]! = f.val b[j]!) :
    a = b :=
  ext_getElem! hs fun j hj => f.val_inj (ha j) (hb j) (h j hj)

/-- The size of an unpacked vector of `k` elements. -/
theorem Shape.size_unpack_vec (s : Shape) {k : Nat} (b : ByteArray) (hb : b.size = s.vecBytes k)
    (hk : s.field = .gf16 → k % 2 = 0) : (s.field.unpack b).size = k := by
  rw [Field.size_unpack]
  unfold Shape.vecBytes at hb
  revert hk hb
  cases s.field <;> intro hb hk <;> simp only at hb ⊢ <;> [have := hk rfl; skip] <;> omega

/-- Size and reducedness of an array of size `N`. -/
def Field.SizedReduced (f : Field) (N : Nat) (a : ByteArray) : Prop := a.size = N ∧ f.Reduced a

/-- An `axpy` into a slice within `N` keeps arrays of size `N` reduced. -/
theorem Field.sizedReduced_axpy (f : Field) {N off len : Nat} (h : off + len ≤ N) (c : UInt8)
    (x : ByteArray) (xOff : Nat) {acc : ByteArray} (hacc : f.SizedReduced N acc) :
    f.SizedReduced N (axpy f.mulTable acc off c x xOff len) :=
  ⟨by rw [size_axpy, hacc.1], f.reduced_axpy _ _ _ _ _ (by rw [hacc.1]; exact h) hacc.2⟩

/-- Two nested loops of `axpy` into `[0, m)` keep arrays of size `m` reduced. -/
theorem Field.sizedReduced_foldl_foldl_axpy (f : Field) (outer : List Nat)
    (inner : Nat → List Nat) (c : Nat → Nat → UInt8) (x : ByteArray) (off : Nat → Nat → Nat)
    (m : Nat) {acc : ByteArray} (hacc : f.SizedReduced m acc) :
    f.SizedReduced m (outer.foldl (fun acc i => (inner i).foldl (fun acc k =>
      axpy f.mulTable acc 0 (c i k) x (off i k) m) acc) acc) :=
  foldl_invariant _ _ _ (fun i _ acc h => foldl_invariant _ _ _
    (fun _ _ _ h => f.sizedReduced_axpy (by omega) _ _ _ h) acc h) acc hacc

/-- Three nested loops of `axpy` into slices within `N` keep arrays of size `N` reduced. -/
theorem Field.sizedReduced_foldl3_axpy (f : Field) (L1 : List Nat) (L2 : Nat → List Nat)
    (L3 : Nat → Nat → List Nat) (off : Nat → Nat → Nat) (c : Nat → Nat → Nat → UInt8)
    (x : ByteArray) (xOff : Nat → Nat → Nat → Nat) (m N : Nat)
    (hoff : ∀ i ∈ L1, ∀ j ∈ L2 i, off i j + m ≤ N) {acc : ByteArray}
    (hacc : f.SizedReduced N acc) :
    f.SizedReduced N (L1.foldl (fun acc i => (L2 i).foldl (fun acc j => (L3 i j).foldl
      (fun acc k => axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m) acc) acc) acc) :=
  foldl_invariant _ _ _ (fun i hi acc h => foldl_invariant _ _ _ (fun j hj acc h =>
    foldl_invariant _ _ _ (fun _ _ _ h => f.sizedReduced_axpy (hoff i hi j hj) _ _ _ h) acc h)
    acc h) acc hacc

namespace Shape

variable (s : Shape)

/-- `evalP1` gives `m` reduced elements. -/
theorem sizedReduced_evalP1 (p1 vin : ByteArray) : s.field.SizedReduced s.m (s.evalP1 p1 vin) := by
  rw [evalP1_eq_foldl]
  exact s.field.sizedReduced_foldl_foldl_axpy _ _ _ _ _ _
    ⟨by change (Array.replicate s.m 0).size = s.m; simp, s.field.reduced_replicate _⟩

/-- `publicMap` gives `m` reduced elements. -/
theorem sizedReduced_publicMap (p1 p2 p3 x : ByteArray) :
    s.field.SizedReduced s.m (s.publicMap p1 p2 p3 x) := by
  rw [publicMap_eq_foldl]
  exact s.field.sizedReduced_foldl_foldl_axpy _ _ _ _ _ _
    (s.field.sizedReduced_foldl_foldl_axpy _ _ _ _ _ _
    (s.field.sizedReduced_foldl_foldl_axpy _ _ _ _ _ _
    ⟨by change (Array.replicate s.m 0).size = s.m; simp, s.field.reduced_replicate _⟩))

/-- `p1OPlusP2` keeps `P₂`'s size and reducedness. -/
theorem sizedReduced_p1OPlusP2 (e : Expanded) (h : s.field.SizedReduced (s.v * s.m * s.m) e.p2) :
    s.field.SizedReduced (s.v * s.m * s.m) (s.p1OPlusP2 e) := by
  rw [p1OPlusP2_eq_foldl]
  exact s.field.sizedReduced_foldl3_axpy _ _ _ _ _ _ _ _ _ s.rect_block_le h

/-- `sMat` keeps `T`'s size and reducedness. -/
theorem sizedReduced_sMat (e : Expanded) (t : ByteArray)
    (h : s.field.SizedReduced (s.v * s.m * s.m) t) :
    s.field.SizedReduced (s.v * s.m * s.m) (s.sMat e t) := by
  rw [sMat_eq_foldl]
  exact s.field.sizedReduced_foldl3_axpy _ _ _ _ _ _ _ _ _ s.rect_block_le h

/-- `p3` gives `triangle m · m` reduced elements. -/
theorem sizedReduced_p3 (e : Expanded) (t : ByteArray) :
    s.field.SizedReduced (triangle s.m * s.m) (s.p3 e t) := by
  have hx : s.field.Reduced (s.p3Product e t) := by
    have hoff : ∀ a ∈ List.range' 0 s.m, ∀ b ∈ List.range' 0 s.m,
        (a * s.m + b) * s.m + s.m ≤ s.m * s.m * s.m := by
      intro a ha b hb
      simp only [List.mem_range'_1] at ha hb
      exact block_end_le (mul_add_lt_mul (by omega) (by omega))
    exact (s.field.sizedReduced_foldl3_axpy _ _ _ _ _ _ _ _ _ hoff
      ⟨by change (Array.replicate (s.m * s.m * s.m) 0).size = _; simp,
        s.field.reduced_replicate _⟩).2
  rw [p3_eq_foldl]
  refine foldl_invariant _ _ _
    (fun a ha acc h => foldl_invariant _ _ _ (fun b hb acc h => ?_) acc h)
    _ ⟨by change (Array.replicate (triangle s.m * s.m) 0).size = _; simp,
      s.field.reduced_replicate _⟩
  simp only [List.mem_range'_1] at ha hb
  have hle : triIndex s.m a b * s.m + s.m ≤ triangle s.m * s.m :=
    block_end_le (triIndex_lt_triangle (by omega) (by omega))
  refine ⟨by rw [size_p3Step, h.1], ?_⟩
  unfold p3Step
  have h1 := s.field.reduced_addInto (triIndex s.m a b * s.m) ((a * s.m + b) * s.m) s.m
    (by rw [h.1]; exact hle) h.2 hx
  split
  · exact s.field.reduced_addInto _ _ _ (by rw [size_addInto, h.1]; exact hle) h1 hx
  · exact h1

end Shape

namespace Shape

variable (s : Shape)

/-- `applySystem` as a fold. -/
theorem applySystem_eq_foldl (l x : ByteArray) : s.applySystem l x =
    (List.range' 0 s.m).foldl (fun acc j => axpy s.field.mulTable acc 0 x[j]! l (j * s.m) s.m)
      (ByteArray.mk (Array.replicate s.m 0)) := by
  simp [Shape.applySystem, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- **`applySystem` computes `L x`**: coordinate `k` is `∑_j L[k][j] x_j`. -/
theorem val_applySystem (l x : ByteArray) (k : Fin s.m) :
    s.field.val (s.applySystem l x)[k.val]! =
      ∑ j : Fin s.m, s.field.val x[j.val]! * s.field.val l[j.val * s.m + k]! := by
  rw [applySystem_eq_foldl, s.field.val_foldl_add (fun j acc => axpy s.field.mulTable acc 0
      x[j]! l (j * s.m) s.m) _ s.m (fun _ _ => size_axpy ..) _
      (fun _ _ acc h e => s.field.val_axpy_eq_add _ _ _ _ _ _ (by omega) e) _
      (by change (Array.replicate s.m 0).size = s.m; simp),
    getElem!_replicate_zero, Field.val_zero, zero_add, sum_map_range'_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Field.axpyTerm, k.isLt]

/-- The vinegar loop of `signatureVector`: `x_v + O x`. -/
def oilShift (o vin x : ByteArray) : ByteArray :=
  (List.range' 0 s.m).foldl (fun wv j => axpy s.field.mulTable wv 0 x[j]! o (j * s.v) s.v) vin

/-- `signatureVector` is `x_v + O x` followed by `x`. -/
theorem signatureVector_eq (o vin x : ByteArray) :
    s.signatureVector o vin x = s.oilShift o vin x ++ x := by
  simp [Shape.signatureVector, Shape.oilShift, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- `oilShift` keeps the size. -/
theorem size_oilShift (o vin x : ByteArray) : (s.oilShift o vin x).size = vin.size :=
  size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _

/-- **`oilShift` computes `x_v + O x`.** -/
theorem val_oilShift (o vin x : ByteArray) (hvin : vin.size = s.v) (i : Fin s.v) :
    s.field.val (s.oilShift o vin x)[i.val]! =
      (s.vecOf vin 0 s.v + s.oMat o *ᵥ s.vecOf x 0 s.m) i := by
  rw [oilShift, s.field.val_foldl_add (fun j acc => axpy s.field.mulTable acc 0 x[j]! o
      (j * s.v) s.v) _ s.v (fun _ _ => size_axpy ..) _
      (fun _ _ acc h e => s.field.val_axpy_eq_add _ _ _ _ _ _ (by omega) e) _ hvin,
    sum_map_range'_zero]
  simp only [Pi.add_apply, mulVec, dotProduct, vecOf, oMat, Nat.zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Field.axpyTerm, i.isLt, mul_comm]

/-- `oilShift` keeps an array reduced. -/
theorem reduced_oilShift (o vin x : ByteArray) (hvin : vin.size = s.v)
    (h : s.field.Reduced vin) : s.field.Reduced (s.oilShift o vin x) :=
  (foldl_invariant (fun a => a.size = s.v ∧ s.field.Reduced a) _ _
    (fun _ _ acc ⟨hs, hr⟩ => ⟨by rw [size_axpy, hs],
      s.field.reduced_axpy _ _ _ _ _ (by omega) hr⟩) vin ⟨hvin, h⟩).2


/-- **A signing attempt's signature verifies** under the public key of the same expanded key:
`P₁`, `P₂` as bytes and `P₃` packed. Needs `m ≤ n`, even `v` and `m` over `GF(16)` (whole
bytes), `P₂` of `v o m` elements and a salt of `saltBytes`. -/
theorem verifyWith_signAttempt (e : Expanded) (skSeed msg salt : ByteArray) (ctr : Nat)
    (sig : ByteArray) (hmn : s.m ≤ s.n) (hev : s.field = .gf16 → s.v % 2 = 0 ∧ s.m % 2 = 0)
    (hp1 : e.p1 = s.field.unpack e.p1Bytes) (hp2 : e.p2 = s.field.unpack e.p2Bytes)
    (hp2s : e.p2.size = s.v * s.m * s.m) (hsalt : salt.size = saltBytes)
    (h : s.signAttempt skSeed e.o e.p1 (s.sMat e (s.p1OPlusP2 e)) msg salt ctr = some sig) :
    s.verifyWith e.p1Bytes e.p2Bytes (s.field.pack (s.p3 e (s.p1OPlusP2 e))) msg sig = true := by
  have hvin : (s.vinegar msg salt skSeed ctr).size = s.v :=
    s.size_unpack_vec _ (Keccak.shake256_size _ _) (fun h => (hev h).1)
  have hyUs : (s.field.unpack (s.digest msg salt)).size = s.m :=
    s.size_unpack_vec _ (Keccak.shake256_size _ _) (fun h => (hev h).2)
  unfold signAttempt at h
  simp only at h
  split at h
  · simp at h
  · rename_i x _
    split at h
    · rename_i hsol
      obtain rfl := Option.some.inj h
      set vin := s.vinegar msg salt skSeed ctr with hvinDef
      set yU := s.field.unpack (s.digest msg salt) with hyU
      set T := s.p1OPlusP2 e
      set l := s.linearSystem (s.sMat e T) vin
      set p3 := s.p3 e T
      simp only [solves, Bool.and_eq_true, beq_iff_eq] at hsol
      obtain ⟨⟨hxs, hxr⟩, hax⟩ := hsol
      have hxR := s.field.reduced_of_isReduced _ hxr
      obtain ⟨wv, hwv⟩ : ∃ w, w = s.oilShift e.o vin x := ⟨_, rfl⟩
      have hsvq : s.signatureVector e.o vin x = wv ++ x := by rw [signatureVector_eq, hwv]
      have hwvs : wv.size = s.v := by rw [hwv, size_oilShift, hvin]
      have hvinR : s.field.Reduced vin := s.field.reduced_unpack _
      have hsvR : s.field.Reduced (wv ++ x) :=
        s.field.reduced_append (hwv ▸ s.reduced_oilShift _ _ _ hvin hvinR) hxR
      have hsvs : (wv ++ x).size = s.v + s.m := by rw [ByteArray.size_append, hwvs, hxs]
      have hvm : s.v + s.m = s.n := by unfold Shape.v; omega
      have hpk : (s.field.pack (wv ++ x)).size = s.vecBytes s.n := by
        rw [Field.size_pack, hsvs, hvm]
        unfold Shape.vecBytes
        cases s.field <;> rfl
      have hp3R := s.sizedReduced_p3 e T
      have hp3 : s.field.unpack (s.field.pack p3) = p3 := by
        refine s.field.unpack_pack _ hp3R.2 fun h => ?_
        rw [hp3R.1, Nat.mul_mod, (hev h).2, Nat.mul_zero, Nat.zero_mod]
      have hsv : s.field.unpack (s.field.pack (wv ++ x)) = wv ++ x := by
        refine s.field.unpack_pack _ hsvR fun h => ?_
        rw [hsvs]; have := hev h; omega
      -- The linear system: `x_vᵀ Sₖ x = x_vᵀ P₁ₖ x_v + yₖ`.
      have hsys : ∀ k : Fin s.m,
          s.vecOf vin 0 s.v ⬝ᵥ (signMatrix (s.oMat e.o) (s.p1Mat e.p1) (s.rectMat e.p2) k *ᵥ
            s.vecOf x 0 s.m) =
          s.vecOf vin 0 s.v ⬝ᵥ (s.p1Mat e.p1 k *ᵥ s.vecOf vin 0 s.v) + s.field.val yU[k.val]! := by
        intro k
        have hP := (s.sizedReduced_evalP1 e.p1 vin).1
        have hr := congrArg (fun a => s.field.val a[k.val]!) hax
        have hadd : s.field.addTerm 0 yU 0 s.m k = s.field.val yU[k.val]! := by
          simp [Field.addTerm, k.isLt]
        rw [val_applySystem, s.field.val_addInto_eq_add _ _ _ _ _ (by rw [hP]; simp), val_evalP1,
          hadd] at hr
        rw [← rectMat_sMat _ _ hp2s, dotProduct_mulVec, ← hr]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← val_linearSystem, mul_comm]
        simp [vecOf, l, T]
      have hy : s.publicMap e.p1 e.p2 p3 (wv ++ x) = yU := by
        refine s.field.eq_of_val_eq (by rw [(s.sizedReduced_publicMap ..).1, hyUs])
          (s.sizedReduced_publicMap ..).2 (s.field.reduced_unpack _) fun j hj => ?_
        rw [(s.sizedReduced_publicMap ..).1] at hj
        have ha : s.vecOf (wv ++ x) 0 s.v = s.vecOf vin 0 s.v + s.oMat e.o *ᵥ s.vecOf x 0 s.m := by
          funext i
          rw [← val_oilShift _ _ _ _ hvin, ← hwv]
          simp only [vecOf, Nat.zero_add]
          rw [getElem!_append_of_lt (by rw [hwvs]; exact i.isLt)]
        have hb : s.vecOf (wv ++ x) s.v s.m = s.vecOf x 0 s.m := by
          funext i
          simp only [vecOf, Nat.zero_add]
          rw [← hwvs, getElem!_append_size_add]
        have := val_publicMap s e.p1 e.p2 p3 (wv ++ x) ⟨j, hj⟩
        rw [ha, hb, p3Mat_p3 _ _ hp2s] at this
        rw [this]
        exact eval_signature_blocks_eq (s.oMat e.o) (s.p1Mat e.p1) (s.rectMat e.p2)
          (s.vecOf vin 0 s.v) (s.vecOf x 0 s.m) (fun k => s.field.val yU[k.val]!) hsys ⟨j, hj⟩
      unfold verifyWith
      rw [hsvq]
      simp only [ByteArray.size_append, hpk, hsalt, bne_self_eq_false, Bool.false_eq_true,
        ite_false]
      rw [ByteArray.extract_append_eq_left hpk.symm,
        ByteArray.extract_append_eq_right hpk.symm (by rw [hpk, hsalt]), hsv, ← hp1, ← hp2, hp3,
        hy, hyU, Field.pack_unpack]
      simp
    · simp at h


/-- **A signature of `signWith` verifies** under the public key of the same expanded key
(the conditions of `verifyWith_signAttempt`). -/
theorem verifyWith_signWith (e : Expanded) (skSeed msg salt sig : ByteArray)
    (hmn : s.m ≤ s.n) (hev : s.field = .gf16 → s.v % 2 = 0 ∧ s.m % 2 = 0)
    (hp1 : e.p1 = s.field.unpack e.p1Bytes) (hp2 : e.p2 = s.field.unpack e.p2Bytes)
    (hp2s : e.p2.size = s.v * s.m * s.m) (hsalt : salt.size = saltBytes)
    (h : s.signWith skSeed e.o e.p1 (s.sMat e (s.p1OPlusP2 e)) msg salt = some sig) :
    s.verifyWith e.p1Bytes e.p2Bytes (s.field.pack (s.p3 e (s.p1OPlusP2 e))) msg sig = true := by
  obtain ⟨ctr, _, hc⟩ := List.exists_of_findSome?_eq_some h
  exact s.verifyWith_signAttempt e skSeed msg salt ctr sig hmn hev hp1 hp2 hp2s hsalt hc

/-- The size conditions of a shape that correctness uses, as one check: `m ≤ n`, whole bytes
over `GF(16)`, and the unpacked and packed sizes of `P₂`, `S` and `P₃`. -/
def sizesFit : Bool :=
  decide (s.m ≤ s.n) && (s.field != .gf16 || (s.v % 2 == 0 && s.m % 2 == 0)) &&
    (match s.field with | .gf16 => 2 * s.p2Bytes | .gf256 => s.p2Bytes) == s.v * s.m * s.m &&
    (match s.field with | .gf16 => s.v * s.m * s.m / 2 | .gf256 => s.v * s.m * s.m) ==
      s.p2Bytes &&
    (match s.field with | .gf16 => triangle s.m * s.m / 2 | .gf256 => triangle s.m * s.m) ==
      s.p3Bytes &&
    s.p1Bytes + s.p2Bytes + s.p3Bytes == s.expandedPublicKeyBytes

/-- The specification's shapes fit. -/
theorem sizesFit_of_mem (p : ParamSet) (hp : p ∈ allParamSets) : p.shape.sizesFit = true := by
  revert p; decide

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- **Honest signatures verify**: for every parameter set of the specification, a 32-byte
secret seed and a 16-byte salt, a signature that `sign` returns under `keygenFromSeed`'s secret
key passes `verify` under its public key. -/
theorem verify_sign (hp : p ∈ allParamSets) (skSeed msg salt sig : ByteArray)
    (hseed : skSeed.size = skSeedBytes) (hsalt : salt.size = saltBytes)
    (h : p.sign (p.keygenFromSeed skSeed).2 msg salt = some sig) :
    p.verify (p.keygenFromSeed skSeed).1 msg sig = true := by
  have hfit := Shape.sizesFit_of_mem p hp
  simp only [Shape.sizesFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hfit
  obtain ⟨⟨⟨⟨⟨hmn, hev⟩, hp2u⟩, hp2p⟩, hp3p⟩, hpk⟩ := hfit
  have hev' : p.shape.field = .gf16 → p.shape.v % 2 = 0 ∧ p.shape.m % 2 = 0 :=
    fun h => hev.resolve_left (not_not.mpr h)
  have hpkB : p.publicKeyBytes = match p.format with
      | .classic => p.shape.expandedPublicKeyBytes
      | _ => p.shape.compressedPublicKeyBytes := rfl
  unfold ParamSet.sign ParamSet.verify ParamSet.keygenFromSeed at *
  rw [hpkB]
  set s := p.shape
  set e := s.expand skSeed with he
  set T := s.p1OPlusP2 e with hT
  set p3 := s.p3 e T with hp3def
  -- The sizes of the expanded key.
  have hstream : (aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).size = s.p1Bytes + s.p2Bytes :=
    Rijndael.size_ctrKeystream _ _ _ _ (by decide)
  have hp1B : e.p1Bytes.size = s.p1Bytes := by
    change ((aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).extract 0 s.p1Bytes).size = _
    rw [ByteArray.size_extract, hstream]; omega
  have hp2B : e.p2Bytes.size = s.p2Bytes := by
    change ((aesCtr e.pkSeed (s.p1Bytes + s.p2Bytes)).extract s.p1Bytes
      (s.p1Bytes + s.p2Bytes)).size = _
    rw [ByteArray.size_extract, hstream]; omega
  have hoB : e.oBytes.size = s.oBytes := by
    change ((Keccak.shake256 skSeed (pkSeedBytes + s.oBytes)).extract pkSeedBytes
      (pkSeedBytes + s.oBytes)).size = _
    rw [ByteArray.size_extract, Keccak.shake256_size]; omega
  have hpkS : e.pkSeed.size = pkSeedBytes := by
    change ((Keccak.shake256 skSeed (pkSeedBytes + s.oBytes)).extract 0 pkSeedBytes).size = _
    rw [ByteArray.size_extract, Keccak.shake256_size]; omega
  have hp2s : e.p2.size = s.v * s.m * s.m := by
    change (s.field.unpack e.p2Bytes).size = _
    rw [Field.size_unpack, hp2B]; exact hp2u
  have hver := s.verifyWith_signWith e skSeed msg salt sig hmn hev' rfl rfl hp2s hsalt
  have hp3size : (s.field.pack p3).size = s.p3Bytes := by
    rw [Field.size_pack, (s.sizedReduced_p3 e T).1]; exact hp3p
  -- The secret key's `S`, packed and unpacked.
  have hSR := s.sizedReduced_sMat e T (s.sizedReduced_p1OPlusP2 e ⟨hp2s, s.field.reduced_unpack _⟩)
  have hSrt : s.field.unpack (s.field.pack (s.sMat e T)) = s.sMat e T := by
    refine s.field.unpack_pack _ hSR.2 fun h => ?_
    rw [hSR.1, Nat.mul_mod, (hev' h).2, Nat.mul_zero, Nat.zero_mod]
  have hSsize : (s.field.pack (s.sMat e T)).size = s.p2Bytes := by
    rw [Field.size_pack, hSR.1]; exact hp2p
  -- An expanded secret key's slices.
  have hsk : ∀ sig', s.signWith
      ((skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract 0 skSeedBytes)
      (s.field.unpack ((skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        skSeedBytes (skSeedBytes + s.oBytes)))
      (s.field.unpack ((skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        (skSeedBytes + s.oBytes) (skSeedBytes + s.oBytes + s.p1Bytes)))
      (s.field.unpack ((skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        (skSeedBytes + s.oBytes + s.p1Bytes) (skSeedBytes + s.oBytes + s.p1Bytes + s.p2Bytes)))
      msg salt = some sig' →
      s.signWith skSeed e.o e.p1 (s.sMat e T) msg salt = some sig' := by
    intro sig' h'
    open Assay.Kat.Bytes in
    have e0 : (skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        0 skSeedBytes = skSeed := by
      rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed]; omega),
        extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed]; omega),
        extract_prefix_of_size _ _ hseed]
    open Assay.Kat.Bytes in
    have e1 : (skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        skSeedBytes (skSeedBytes + s.oBytes) = e.oBytes := by
      rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed, hoB]; omega),
        extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed, hoB]; omega),
        ByteArray.extract_append_eq_right hseed.symm (by rw [hseed, hoB])]
    open Assay.Kat.Bytes in
    have e2 : (skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        (skSeedBytes + s.oBytes) (skSeedBytes + s.oBytes + s.p1Bytes) = e.p1Bytes := by
      rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hseed, hoB, hp1B]; omega),
        ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append, hseed, hoB])
          (by simp only [ByteArray.size_append, hseed, hoB, hp1B])]
    have e3 : (skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e T)).extract
        (skSeedBytes + s.oBytes + s.p1Bytes) (skSeedBytes + s.oBytes + s.p1Bytes + s.p2Bytes) =
        s.field.pack (s.sMat e T) :=
      ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append, hseed, hoB, hp1B])
        (by simp only [ByteArray.size_append, hseed, hoB, hp1B, hSsize])
    rw [e0, e1, e2, e3, hSrt] at h'
    exact h'
  have hsz1 : (e.p1Bytes ++ e.p2Bytes ++ s.field.pack p3).size = s.expandedPublicKeyBytes := by
    simp only [ByteArray.size_append, hp1B, hp2B, hp3size, hpk]
  have hsz2 : (e.pkSeed ++ s.field.pack p3).size = s.compressedPublicKeyBytes := by
    simp only [ByteArray.size_append, hpkS, hp3size, Shape.compressedPublicKeyBytes]
  cases hf : p.format <;> simp only [hf] at h ⊢ <;> simp only [← he, ← hT, ← hp3def] at h ⊢
  · -- classic
    have hs' := hsk sig h
    simp only [hsz1, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [extract_append_of_le _ _ (by simp only [ByteArray.size_append, hp1B]; omega),
      extract_prefix_of_size _ _ hp1B,
      extract_append_append_mid _ _ _ hp1B.symm (by rw [hp1B, hp2B]),
      ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append, hp1B, hp2B])
        (by simp only [ByteArray.size_append, hp1B, hp2B, hp3size, hpk])]
    exact hver hs'
  · -- pkc
    have hs' := hsk sig h
    simp only [hsz2, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [extract_prefix_of_size _ _ hpkS,
      ByteArray.extract_append_eq_right hpkS.symm (by rw [hpkS, hp3size]; rfl)]
    exact hver hs'
  · -- pkc_skc
    simp only [hsz2, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [extract_prefix_of_size _ _ hpkS,
      ByteArray.extract_append_eq_right hpkS.symm (by rw [hpkS, hp3size]; rfl)]
    exact hver h

end ParamSet

end UOV
