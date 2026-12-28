/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Model
public import UOV.KeyGen
public import Assay.Multivariate.OilVinegar
import Mathlib.Tactic.Ring

/-!
# Key generation as matrix algebra (proofs)

The key-generation loops compute the matrices of `Assay.Multivariate`: `P₁ O + P₂`
(`rectMat_p1OPlusP2`), the secret key's `S = (P₁ + P₁ᵀ) O + P₂`, Assay's `signMatrix`
(`rectMat_sMat`), and `P₃ = upper(Oᵀ P₁ O + Oᵀ P₂)`, Assay's `publicP3` (`p3Mat_p3`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Multivariate Matrix Assay.Kat.Bytes

/-- What `axpy` adds to coordinate `k < m` of block `B` when it writes block `B'`: its term if
`B' = B`, zero otherwise. -/
theorem Field.axpyTerm_block (f : Field) {m k : Nat} (hk : k < m) (B B' : Nat) (c : UInt8)
    (x : ByteArray) (xOff : Nat) :
    f.axpyTerm (B' * m) c x xOff m (B * m + k) =
      if B' = B then f.val c * f.val x[xOff + k]! else 0 := by
  unfold Field.axpyTerm
  by_cases h : B' = B
  · subst h
    have h' : B' * m ≤ B' * m + k ∧ B' * m + k < B' * m + m := by omega
    simp only [h', Nat.add_sub_cancel_left, and_self, ite_true]
  · have h' : ¬(B' * m ≤ B * m + k ∧ B * m + k < B' * m + m) :=
      fun h' => h ((mem_block_iff hk B B').mp h')
    simp only [h', h, ite_false]

/-- What `addInto` adds to coordinate `k < m` of block `B` when it writes block `B'`: its term if
`B' = B`, zero otherwise. -/
theorem Field.addTerm_block (f : Field) {m k : Nat} (hk : k < m) (B B' : Nat) (x : ByteArray)
    (xOff : Nat) :
    f.addTerm (B' * m) x xOff m (B * m + k) = if B' = B then f.val x[xOff + k]! else 0 := by
  unfold Field.addTerm
  by_cases h : B' = B
  · subst h
    have h' : B' * m ≤ B' * m + k ∧ B' * m + k < B' * m + m := by omega
    simp only [h', Nat.add_sub_cancel_left, and_self, ite_true]
  · have h' : ¬(B' * m ≤ B * m + k ∧ B * m + k < B' * m + m) :=
      fun h' => h ((mem_block_iff hk B B').mp h')
    simp only [h', h, ite_false]

/-- Three nested loops of `axpy`, the slice fixed by the outer two indices, add the triple sum
of their terms. -/
theorem Field.val_foldl3_axpy (f : Field) (L1 : List Nat) (L2 : Nat → List Nat)
    (L3 : Nat → Nat → List Nat) (off : Nat → Nat → Nat) (c : Nat → Nat → Nat → UInt8)
    (x : ByteArray) (xOff : Nat → Nat → Nat → Nat) (m N : Nat)
    (hoff : ∀ i ∈ L1, ∀ j ∈ L2 i, off i j + m ≤ N) (acc : ByteArray) (hacc : acc.size = N)
    (e : Nat) :
    f.val (L1.foldl (fun acc i => (L2 i).foldl (fun acc j => (L3 i j).foldl (fun acc k =>
      axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m) acc) acc) acc)[e]! =
      f.val acc[e]! + (L1.map fun i => ((L2 i).map fun j => ((L3 i j).map fun k =>
        f.axpyTerm (off i j) (c i j k) x (xOff i j k) m e).sum).sum).sum := by
  -- `val_foldl_add` at each level; the innermost steps are `val_axpy_eq_add`.
  have size3 : ∀ i j (acc : ByteArray), ((L3 i j).foldl (fun acc k =>
      axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m) acc).size = acc.size :=
    fun i j acc => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _
  refine f.val_foldl_add (fun i acc => (L2 i).foldl (fun acc j => (L3 i j).foldl (fun acc k =>
      axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m) acc) acc)
    (fun i e => ((L2 i).map fun j => ((L3 i j).map fun k =>
        f.axpyTerm (off i j) (c i j k) x (xOff i j k) m e).sum).sum) N
    (fun i acc => size_foldl_of_size _ (fun j acc => size3 i j acc) _ _) L1 ?_ acc hacc e
  intro i hi acc h e
  refine f.val_foldl_add (fun j acc => (L3 i j).foldl (fun acc k =>
      axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m) acc)
    (fun j e => ((L3 i j).map fun k => f.axpyTerm (off i j) (c i j k) x (xOff i j k) m e).sum) N
    (fun j acc => size3 i j acc) (L2 i) ?_ acc h e
  intro j hj acc h e
  exact f.val_foldl_add (fun k acc => axpy f.mulTable acc (off i j) (c i j k) x (xOff i j k) m)
    (fun k e => f.axpyTerm (off i j) (c i j k) x (xOff i j k) m e) N (fun _ _ => size_axpy ..) _
    (fun _ _ acc h' e => f.val_axpy_eq_add _ _ _ _ _ _ (by rw [h']; exact hoff i hi j hj) e)
    acc h e

/-- The size of three nested loops of `axpy`. -/
theorem size_foldl3_axpy (t : ByteArray) (L1 : List Nat) (L2 : Nat → List Nat)
    (L3 : Nat → Nat → List Nat) (off : Nat → Nat → Nat) (c : Nat → Nat → Nat → UInt8)
    (x : ByteArray) (xOff : Nat → Nat → Nat → Nat) (m : Nat) (acc : ByteArray) :
    (L1.foldl (fun acc i => (L2 i).foldl (fun acc j => (L3 i j).foldl (fun acc k =>
      axpy t acc (off i j) (c i j k) x (xOff i j k) m) acc) acc) acc).size = acc.size :=
  size_foldl_of_size _ (fun _ _ => size_foldl_of_size _
    (fun _ _ => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _) _ _) _ _

namespace Shape

variable (s : Shape)

/-- `p1OPlusP2` as nested folds. -/
theorem p1OPlusP2_eq_foldl (e : Expanded) : s.p1OPlusP2 e =
    (List.range' 0 s.v).foldl (fun acc i => (List.range' 0 s.m).foldl (fun acc j =>
      (List.range' i (s.v - i)).foldl (fun acc k =>
        axpy s.field.mulTable acc ((i * s.m + j) * s.m) e.o[j * s.v + k]! e.p1
          (triIndex s.v i k * s.m) s.m) acc) acc) e.p2 := by
  simp [Shape.p1OPlusP2, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- `p1OPlusP2` keeps the size of `P₂`. -/
theorem size_p1OPlusP2 (e : Expanded) : (s.p1OPlusP2 e).size = e.p2.size := by
  rw [p1OPlusP2_eq_foldl, size_foldl3_axpy]

/-- The blocks of a `v × o` matrix stored row by row lie within `v o m`. -/
theorem rect_block_le : ∀ i ∈ List.range' 0 s.v, ∀ j ∈ List.range' 0 s.m,
    (i * s.m + j) * s.m + s.m ≤ s.v * s.m * s.m := by
  intro i hi j hj
  simp only [List.mem_range'_1] at hi hj
  exact block_end_le (mul_add_lt_mul (by omega) (by omega))

/-- Of a triple sum of `axpy` terms over the blocks of a `d × o` matrix stored row by row, only
block `(i, j)` reaches coordinate `k` of entry `(i, j)`. -/
theorem sum_rect_blocks (f : Field) {d : Nat} (i : Fin d) (j k : Fin s.m)
    (L3 : Nat → Nat → List Nat) (c : Nat → Nat → Nat → UInt8) (x : ByteArray)
    (xOff : Nat → Nat → Nat → Nat) :
    ((List.range' 0 d).map fun i' => ((List.range' 0 s.m).map fun j' => ((L3 i' j').map fun l =>
      f.axpyTerm ((i' * s.m + j') * s.m) (c i' j' l) x (xOff i' j' l) s.m
        ((i.val * s.m + j) * s.m + k)).sum).sum).sum =
    ((L3 i j).map fun l => f.val (c i j l) * f.val x[xOff i j l + k]!).sum := by
  -- `axpyTerm_block` and `Assay.Kat.Bytes.mul_add_inj`: the other blocks contribute zero.
  simp only [f.axpyTerm_block k.isLt, sum_map_range'_zero]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    refine List.sum_eq_zero fun a ha => ?_
    simp only [List.mem_map] at ha
    obtain ⟨l, _, rfl⟩ := ha
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext (mul_add_inj j'.isLt j.isLt h).2) hj'
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => List.sum_eq_zero fun a ha => ?_
    simp only [List.mem_map] at ha
    obtain ⟨l, _, rfl⟩ := ha
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext (mul_add_inj j'.isLt j.isLt h).1) hi'
  · simp

/-- **`p1OPlusP2` computes `P₁ O + P₂`**, coordinate by coordinate. -/
theorem rectMat_p1OPlusP2 (e : Expanded) (hp2 : e.p2.size = s.v * s.m * s.m) (k : Fin s.m) :
    s.rectMat (s.p1OPlusP2 e) k = s.rectMat e.p2 k + s.p1Mat e.p1 k * s.oMat e.o := by
  ext i j
  simp only [rectMat, Matrix.add_apply, Matrix.mul_apply]
  rw [p1OPlusP2_eq_foldl, s.field.val_foldl3_axpy _ _ _ _ _ _ _ _ _ s.rect_block_le _ hp2,
    sum_rect_blocks, sum_map_range'_eq_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [p1Mat, oMat, Fin.le_def]
  split_ifs <;> simp [mul_comm]

/-- `sMat` as nested folds. -/
theorem sMat_eq_foldl (e : Expanded) (t : ByteArray) : s.sMat e t =
    (List.range' 0 s.v).foldl (fun acc i => (List.range' 0 s.m).foldl (fun acc j =>
      (List.range' 0 (i + 1)).foldl (fun acc k =>
        axpy s.field.mulTable acc ((i * s.m + j) * s.m) e.o[j * s.v + k]! e.p1
          (triIndex s.v k i * s.m) s.m) acc) acc) t := by
  simp [Shape.sMat, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- `sMat` keeps the size of `T`. -/
theorem size_sMat (e : Expanded) (t : ByteArray) : (s.sMat e t).size = t.size := by
  rw [sMat_eq_foldl, size_foldl3_axpy]

/-- **`sMat` adds `P₁ᵀ O`**, coordinate by coordinate. -/
theorem rectMat_sMat_eq (e : Expanded) (t : ByteArray) (ht : t.size = s.v * s.m * s.m)
    (k : Fin s.m) : s.rectMat (s.sMat e t) k = s.rectMat t k + (s.p1Mat e.p1 k)ᵀ * s.oMat e.o := by
  ext i j
  simp only [rectMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sMat_eq_foldl, s.field.val_foldl3_axpy _ _ _ _ _ _ _ _ _ s.rect_block_le _ ht,
    sum_rect_blocks, sum_map_range'_succ_eq_sum_ite _ i.isLt]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [p1Mat, oMat, Fin.le_def]
  split_ifs <;> simp [mul_comm]

/-- **The secret key's `S` is Assay's `signMatrix`**: `(P₁ + P₁ᵀ) O + P₂`. -/
theorem rectMat_sMat (e : Expanded) (hp2 : e.p2.size = s.v * s.m * s.m) (k : Fin s.m) :
    s.rectMat (s.sMat e (s.p1OPlusP2 e)) k =
      signMatrix (s.oMat e.o) (s.p1Mat e.p1) (s.rectMat e.p2) k := by
  rw [rectMat_sMat_eq _ _ _ (by rw [size_p1OPlusP2, hp2]), rectMat_p1OPlusP2 _ _ hp2, signMatrix,
    Matrix.add_mul]
  abel

/-- `X = Oᵀ T`, all `o × o` entries: the first loop of `p3`. -/
def p3Product (e : Expanded) (t : ByteArray) : ByteArray :=
  (List.range' 0 s.m).foldl (fun acc a => (List.range' 0 s.m).foldl (fun acc b =>
    (List.range' 0 s.v).foldl (fun acc i =>
      axpy s.field.mulTable acc ((a * s.m + b) * s.m) e.o[a * s.v + i]! t ((i * s.m + b) * s.m)
        s.m) acc) acc) (ByteArray.mk (Array.replicate (s.m * s.m * s.m) 0))

/-- One step of `p3`'s second loop: add `X_ab` and, above the diagonal, `X_ba` into entry
`(a, b)` of the triangle. -/
def p3Step (x : ByteArray) (a b : Nat) (acc : ByteArray) : ByteArray :=
  let out := addInto acc (triIndex s.m a b * s.m) x ((a * s.m + b) * s.m) s.m
  if a < b then addInto out (triIndex s.m a b * s.m) x ((b * s.m + a) * s.m) s.m else out

/-- `p3` as the product `X = Oᵀ T` and the fold of `p3Step`. -/
theorem p3_eq_foldl (e : Expanded) (t : ByteArray) : s.p3 e t =
    (List.range' 0 s.m).foldl (fun acc a => (List.range' a (s.m - a)).foldl
      (fun acc b => s.p3Step (s.p3Product e t) a b acc) acc)
      (ByteArray.mk (Array.replicate (triangle s.m * s.m) 0)) := by
  simp [Shape.p3, Shape.p3Step, Shape.p3Product, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  rfl

/-- **The product loop computes `Oᵀ T`**, coordinate by coordinate. -/
theorem val_p3Product (e : Expanded) (t : ByteArray) (a b k : Fin s.m) :
    s.field.val (s.p3Product e t)[(a.val * s.m + b) * s.m + k]! =
      ((s.oMat e.o)ᵀ * s.rectMat t k) a b := by
  have hoff : ∀ a ∈ List.range' 0 s.m, ∀ b ∈ List.range' 0 s.m,
      (a * s.m + b) * s.m + s.m ≤ s.m * s.m * s.m := by
    intro a ha b hb
    simp only [List.mem_range'_1] at ha hb
    exact block_end_le (mul_add_lt_mul (by omega) (by omega))
  rw [p3Product, s.field.val_foldl3_axpy _ _ _ _ _ _ _ _ _ hoff _
      (by change (Array.replicate (s.m * s.m * s.m) 0).size = _; simp),
    getElem!_replicate_zero, show s.field.val 0 = 0 from BinaryField.elem_zero _, zero_add,
    sum_rect_blocks, sum_map_range'_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, oMat, rectMat]

/-- `p3Step` keeps the size. -/
theorem size_p3Step (x : ByteArray) (a b : Nat) (acc : ByteArray) :
    (s.p3Step x a b acc).size = acc.size := by
  unfold p3Step; split <;> simp

/-- `p3Step` adds `X_ab` and, above the diagonal, `X_ba` to the slice of entry `(a, b)`. -/
theorem val_p3Step (x : ByteArray) (a b : Nat) (acc : ByteArray)
    (h : triIndex s.m a b * s.m + s.m ≤ acc.size) (j : Nat) :
    s.field.val (s.p3Step x a b acc)[j]! = s.field.val acc[j]! +
      (s.field.addTerm (triIndex s.m a b * s.m) x ((a * s.m + b) * s.m) s.m j +
        if a < b then s.field.addTerm (triIndex s.m a b * s.m) x ((b * s.m + a) * s.m) s.m j
        else 0) := by
  unfold p3Step
  split
  · rw [s.field.val_addInto_eq_add _ _ _ _ _ (by simpa using h),
      s.field.val_addInto_eq_add _ _ _ _ _ h, add_assoc]
  · rw [s.field.val_addInto_eq_add _ _ _ _ _ h, add_zero]

/-- **`p3` stores `upper(X)`**: entry `(a, b)` of the triangle is `upper(X)_ab` for the
product `X` read as an `o × o` matrix. -/
theorem p3Mat_p3_eq (e : Expanded) (t : ByteArray) (k : Fin s.m) :
    s.p3Mat (s.p3 e t) k =
      Multivariate.upper (fun (a b : Fin s.m) =>
        s.field.val (s.p3Product e t)[(a.val * s.m + b) * s.m + k]!) := by
  set x := s.p3Product e t
  set f := s.field
  ext a b
  have hz : (ByteArray.mk (Array.replicate (triangle s.m * s.m) 0)).size = triangle s.m * s.m := by
    change (Array.replicate (triangle s.m * s.m) 0).size = _; simp
  have hstep : ∀ a' ∈ List.range' 0 s.m, ∀ acc : ByteArray, acc.size = triangle s.m * s.m →
      ∀ j, f.val ((List.range' a' (s.m - a')).foldl
        (fun acc b => s.p3Step x a' b acc) acc)[j]! = f.val acc[j]! +
        ((List.range' a' (s.m - a')).map fun b' =>
          f.addTerm (triIndex s.m a' b' * s.m) x ((a' * s.m + b') * s.m) s.m j +
          if a' < b' then f.addTerm (triIndex s.m a' b' * s.m) x ((b' * s.m + a') * s.m) s.m j
          else 0).sum := by
    intro a' ha' acc hacc j
    refine f.val_foldl_add (fun b acc => s.p3Step x a' b acc) (fun b' j =>
        f.addTerm (triIndex s.m a' b' * s.m) x ((a' * s.m + b') * s.m) s.m j +
        if a' < b' then f.addTerm (triIndex s.m a' b' * s.m) x ((b' * s.m + a') * s.m) s.m j
        else 0) (triangle s.m * s.m)
      (fun b acc => s.size_p3Step x a' b acc) _ ?_ acc hacc j
    intro b' hb' acc h j
    simp only [List.mem_range'_1] at ha' hb'
    exact s.val_p3Step x a' b' acc
      (by rw [h]; exact block_end_le (triIndex_lt_triangle (by omega) (by omega))) j
  simp only [p3Mat, Multivariate.upper, Fin.le_def]
  by_cases hab : a.val ≤ b.val
  · simp only [hab, ite_true]
    rw [p3_eq_foldl, f.val_foldl_add (fun a' acc => (List.range' a' (s.m - a')).foldl
        (fun acc b => s.p3Step x a' b acc) acc) _ (triangle s.m * s.m)
      (fun a' acc => size_foldl_of_size _ (fun b acc => s.size_p3Step x a' b acc) _ _) _
      hstep _ hz, getElem!_replicate_zero, show f.val 0 = 0 from BinaryField.elem_zero _,
      zero_add, sum_map_range'_zero]
    simp only [sum_map_range'_eq_sum_ite, f.addTerm_block k.isLt]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · by_cases hlt : a.val < b.val
      · simp [hab, hlt, Fin.lt_def]; rfl
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        simp; rfl
    · intro b' _ hb'
      by_cases h : a.val ≤ b'.val
      · have hne : triIndex s.m a b' ≠ triIndex s.m a b :=
          fun h' => hb' (Fin.ext (triIndex_inj h b'.isLt hab b.isLt h').2)
        simp [h, hne]
      · simp [h]
    · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      by_cases h : a'.val ≤ b'.val
      · have hne : triIndex s.m a' b' ≠ triIndex s.m a b :=
          fun h' => ha' (Fin.ext (triIndex_inj h b'.isLt hab b.isLt h').1)
        simp [h, hne]
      · simp [h]
    · simp
  · have h1 : ¬ a < b := fun h => hab (le_of_lt h)
    have h2 : ¬ a = b := fun h => hab (h ▸ le_refl _)
    simp only [hab, h1, h2, ite_false]

/-- **The public key's `P₃` is Assay's `publicP3`**: `upper(Oᵀ P₁ O + Oᵀ P₂)`. -/
theorem p3Mat_p3 (e : Expanded) (hp2 : e.p2.size = s.v * s.m * s.m) (k : Fin s.m) :
    s.p3Mat (s.p3 e (s.p1OPlusP2 e)) k =
      publicP3 (s.oMat e.o) (s.p1Mat e.p1 k) (s.rectMat e.p2 k) := by
  rw [p3Mat_p3_eq, publicP3]
  congr 1
  ext a b
  rw [val_p3Product, rectMat_p1OPlusP2 _ _ hp2, Matrix.mul_add, Matrix.mul_assoc, add_comm]

end Shape

end UOV
