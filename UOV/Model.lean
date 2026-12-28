/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Folds
public import UOV.Layout
public import UOV.Sign
public import UOV.Verify
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.CharP.Algebra
public import Assay.BinaryField.Moduli
import Mathlib.Tactic.Ring

/-!
# The byte arrays as matrices (proofs)

The reference stores `P₁` (upper triangular, row by row), `P₂`, `S` (row by row) and `P₃` (upper
triangular) entry by entry, each entry the vector of its `m` coordinates, and `O` column by
column. Read through `Field.val`, they are matrices over `F₂[x] / (modulus)` (`p1Mat`, `p2Mat`,
`p3Mat`, `oMat`), and the signing and verification loops compute the matrix expressions of
`Assay.Multivariate`: `x_vᵀ P₁ₖ x_v` (`val_evalP1`), the rows `x_vᵀ Sₖ` (`val_linearSystem`) and
the public system's value (`val_publicMap`).
-/

@[expose] public section

namespace UOV

open Assay Matrix Assay.Kat.Bytes

/-- The base fields' moduli are irreducible (Assay's `field4` and `field8`). -/
theorem Field.irreducible (f : Field) : Irreducible f.binaryField.modulus := by
  cases f
  · exact BinaryField.irreducible_field4
  · exact BinaryField.irreducible_field8

instance (f : Field) : Fact (Irreducible f.binaryField.modulus) := ⟨f.irreducible⟩

/-- The quotient rings have characteristic two: they are fields over `ZMod 2`. -/
instance (f : Field) : CharP f.K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) f.K).injective 2

namespace Shape

variable (s : Shape)

/-- The vector of `d` elements of `x` from offset `off`. -/
noncomputable def vecOf (x : ByteArray) (off d : Nat) : Fin d → s.field.K :=
  fun i => s.field.val x[off + i]!

/-- Coordinate `k` of `P₁`: the upper-triangular `v × v` matrix stored row by row. -/
noncomputable def p1Mat (p1 : ByteArray) (k : Fin s.m) : Matrix (Fin s.v) (Fin s.v) s.field.K :=
  fun i j => if i ≤ j then s.field.val p1[triIndex s.v i j * s.m + k]! else 0

/-- Coordinate `k` of a `v × o` block stored row by row (`P₂`, `S`, `P₁ O + P₂`). -/
noncomputable def rectMat (a : ByteArray) (k : Fin s.m) : Matrix (Fin s.v) (Fin s.m) s.field.K :=
  fun i j => s.field.val a[(i.val * s.m + j) * s.m + k]!

/-- Coordinate `k` of `P₃`: the upper-triangular `o × o` matrix stored row by row. -/
noncomputable def p3Mat (p3 : ByteArray) (k : Fin s.m) : Matrix (Fin s.m) (Fin s.m) s.field.K :=
  fun a b => if a ≤ b then s.field.val p3[triIndex s.m a b * s.m + k]! else 0

/-- The secret matrix `O`, stored column by column: entry `(l, j)` at `j v + l`. -/
noncomputable def oMat (o : ByteArray) : Matrix (Fin s.v) (Fin s.m) s.field.K :=
  fun l j => s.field.val o[j.val * s.v + l]!

/-- `evalP1` as nested folds. -/
theorem evalP1_eq_foldl (p1 vin : ByteArray) : s.evalP1 p1 vin =
    (List.range' 0 s.v).foldl (fun acc i => (List.range' i (s.v - i)).foldl (fun acc k =>
      axpy s.field.mulTable acc 0 (gmul s.field.mulTable vin[i]! vin[k]!) p1
        (triIndex s.v i k * s.m) s.m) acc) (ByteArray.mk (Array.replicate s.m 0)) := by
  simp [Shape.evalP1, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- **`evalP1` computes `x_vᵀ P₁ₖ x_v`**, coordinate by coordinate. -/
theorem val_evalP1 (p1 vin : ByteArray) (k : Fin s.m) :
    s.field.val (s.evalP1 p1 vin)[k.val]! =
      s.vecOf vin 0 s.v ⬝ᵥ (s.p1Mat p1 k *ᵥ s.vecOf vin 0 s.v) := by
  -- Two applications of `val_foldl_add` (the inner loop is the outer loop's step), then the
  -- sums over `range'` as sums over `Fin v` with the triangle's indicator.
  set f := s.field
  have hinner : ∀ (i : Nat) (acc : ByteArray), acc.size = s.m → ∀ j,
      f.val ((List.range' i (s.v - i)).foldl (fun acc k =>
        axpy f.mulTable acc 0 (gmul f.mulTable vin[i]! vin[k]!) p1
          (triIndex s.v i k * s.m) s.m) acc)[j]! =
      f.val acc[j]! + ((List.range' i (s.v - i)).map fun k =>
        f.axpyTerm 0 (gmul f.mulTable vin[i]! vin[k]!) p1 (triIndex s.v i k * s.m) s.m j).sum :=
    fun i acc hacc j => f.val_foldl_add
      (fun k acc => axpy f.mulTable acc 0 (gmul f.mulTable vin[i]! vin[k]!) p1
        (triIndex s.v i k * s.m) s.m) _ s.m (fun _ _ => size_axpy ..) _
      (fun _ _ acc h j => f.val_axpy_eq_add _ _ _ _ _ _ (by omega) j) acc hacc j
  rw [evalP1_eq_foldl, f.val_foldl_add (fun i acc => (List.range' i (s.v - i)).foldl
      (fun acc k => axpy f.mulTable acc 0 (gmul f.mulTable vin[i]! vin[k]!) p1
        (triIndex s.v i k * s.m) s.m) acc) _ s.m
      (fun i acc => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _) _
      (fun i _ => hinner i) _ (by change (Array.replicate s.m 0).size = s.m; simp),
    getElem!_replicate_zero, show f.val 0 = 0 from BinaryField.elem_zero _, zero_add,
    sum_map_range'_zero]
  simp only [dotProduct, mulVec, Finset.mul_sum, sum_map_range'_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [p1Mat, vecOf, Field.axpyTerm, Nat.zero_add, Nat.sub_zero, Fin.le_def]
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ite_true, Nat.zero_le, true_and, k.isLt, Field.val_gmul]; ring
  · simp [hij]

/-- `linearSystem` as nested folds. -/
theorem linearSystem_eq_foldl (sMat vin : ByteArray) : s.linearSystem sMat vin =
    (List.range' 0 s.v).foldl (fun acc i => (List.range' 0 s.m).foldl (fun acc j =>
      axpy s.field.mulTable acc (j * s.m) vin[i]! sMat ((i * s.m + j) * s.m) s.m) acc)
      (ByteArray.mk (Array.replicate (s.m * s.m) 0)) := by
  simp [Shape.linearSystem, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- **`linearSystem` computes the rows `x_vᵀ Sₖ`**: entry `j m + k` is `(x_vᵀ Sₖ)_j`. -/
theorem val_linearSystem (sMat vin : ByteArray) (j k : Fin s.m) :
    s.field.val (s.linearSystem sMat vin)[j.val * s.m + k]! =
      (s.vecOf vin 0 s.v ᵥ* s.rectMat sMat k) j := by
  -- As for `val_evalP1`; of the inner loop only block `j` touches entry `j m + k`.
  set f := s.field
  have hinner : ∀ (i : Nat) (acc : ByteArray), acc.size = s.m * s.m → ∀ e,
      f.val ((List.range' 0 s.m).foldl (fun acc j =>
        axpy f.mulTable acc (j * s.m) vin[i]! sMat ((i * s.m + j) * s.m) s.m) acc)[e]! =
      f.val acc[e]! + ((List.range' 0 s.m).map fun j =>
        f.axpyTerm (j * s.m) vin[i]! sMat ((i * s.m + j) * s.m) s.m e).sum :=
    fun i acc hacc e => f.val_foldl_add
      (fun j acc => axpy f.mulTable acc (j * s.m) vin[i]! sMat ((i * s.m + j) * s.m) s.m) _
      (s.m * s.m) (fun _ _ => size_axpy ..) _
      (fun j hj acc h e => f.val_axpy_eq_add _ _ _ _ _ _
        (by rw [h]; exact block_end_le (by simp at hj; omega)) e) acc hacc e
  rw [linearSystem_eq_foldl, f.val_foldl_add (fun i acc => (List.range' 0 s.m).foldl
      (fun acc j => axpy f.mulTable acc (j * s.m) vin[i]! sMat ((i * s.m + j) * s.m) s.m) acc)
      _ (s.m * s.m) (fun i acc => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _) _
      (fun i _ => hinner i) _
      (by change (Array.replicate (s.m * s.m) 0).size = s.m * s.m; simp),
    getElem!_replicate_zero, show f.val 0 = 0 from BinaryField.elem_zero _, zero_add,
    sum_map_range'_zero]
  simp only [vecMul, dotProduct, sum_map_range'_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [Field.axpyTerm, (mem_block_iff k.isLt j.val j.val).mpr rfl, and_self, ite_true,
      vecOf, rectMat, Nat.zero_add, Nat.add_sub_cancel_left]
    rfl
  · intro j' _ hj'
    have h : ¬ (j'.val * s.m ≤ j.val * s.m + k ∧ j.val * s.m + k < j'.val * s.m + s.m) :=
      fun h => hj' (Fin.ext ((mem_block_iff k.isLt j.val j'.val).mp h))
    simp only [Field.axpyTerm, h, ite_false]
  · simp

/-- Two nested loops of `axpy` into the slice `[0, m)` of an accumulator of size `m` add the
double sum of their terms. -/
theorem val_foldl_foldl_axpy (f : Field) (outer : List Nat) (inner : Nat → List Nat)
    (c : Nat → Nat → UInt8) (x : ByteArray) (off : Nat → Nat → Nat) (m : Nat)
    (acc : ByteArray) (hacc : acc.size = m) (e : Nat) :
    f.val (outer.foldl (fun acc i => (inner i).foldl (fun acc k =>
      axpy f.mulTable acc 0 (c i k) x (off i k) m) acc) acc)[e]! =
      f.val acc[e]! + (outer.map fun i =>
        ((inner i).map fun k => f.axpyTerm 0 (c i k) x (off i k) m e).sum).sum := by
  refine f.val_foldl_add (fun i acc => (inner i).foldl (fun acc k =>
      axpy f.mulTable acc 0 (c i k) x (off i k) m) acc)
    (fun i e => ((inner i).map fun k => f.axpyTerm 0 (c i k) x (off i k) m e).sum) m
    (fun _ _ => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _) outer ?_ acc hacc e
  intro i _ acc h e
  exact f.val_foldl_add (fun k acc => axpy f.mulTable acc 0 (c i k) x (off i k) m)
    (fun k e => f.axpyTerm 0 (c i k) x (off i k) m e) m (fun _ _ => size_axpy ..) _
    (fun _ _ acc h e => f.val_axpy_eq_add _ _ _ _ _ _ (by omega) e) acc h e

/-- The size of two nested loops of `axpy`. -/
theorem size_foldl_foldl_axpy (t : ByteArray) (outer : List Nat) (inner : Nat → List Nat)
    (c : Nat → Nat → UInt8) (x : ByteArray) (off : Nat → Nat → Nat) (m : Nat)
    (acc : ByteArray) : (outer.foldl (fun acc i => (inner i).foldl (fun acc k =>
      axpy t acc 0 (c i k) x (off i k) m) acc) acc).size = acc.size :=
  size_foldl_of_size _ (fun _ _ => size_foldl_of_size _ (fun _ _ => size_axpy ..) _ _) _ _

/-- `publicMap` as three nested folds. -/
theorem publicMap_eq_foldl (p1 p2 p3 x : ByteArray) : s.publicMap p1 p2 p3 x =
    let t := s.field.mulTable
    (List.range' 0 s.m).foldl (fun acc a => (List.range' a (s.m - a)).foldl (fun acc b =>
      axpy t acc 0 (gmul t x[s.v + a]! x[s.v + b]!) p3 (triIndex s.m a b * s.m) s.m) acc)
    ((List.range' 0 s.v).foldl (fun acc i => (List.range' 0 s.m).foldl (fun acc j =>
      axpy t acc 0 (gmul t x[i]! x[s.v + j]!) p2 ((i * s.m + j) * s.m) s.m) acc)
    ((List.range' 0 s.v).foldl (fun acc i => (List.range' i (s.v - i)).foldl (fun acc k =>
      axpy t acc 0 (gmul t x[i]! x[k]!) p1 (triIndex s.v i k * s.m) s.m) acc)
      (ByteArray.mk (Array.replicate s.m 0)))) := by
  simp [Shape.publicMap, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- **`publicMap` evaluates the public system** `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]` at `x`. -/
theorem val_publicMap (p1 p2 p3 x : ByteArray) (k : Fin s.m) :
    s.field.val (s.publicMap p1 p2 p3 x)[k.val]! =
      s.vecOf x 0 s.v ⬝ᵥ (s.p1Mat p1 k *ᵥ s.vecOf x 0 s.v) +
      s.vecOf x 0 s.v ⬝ᵥ (s.rectMat p2 k *ᵥ s.vecOf x s.v s.m) +
      s.vecOf x s.v s.m ⬝ᵥ (s.p3Mat p3 k *ᵥ s.vecOf x s.v s.m) := by
  -- Three applications of `val_foldl_foldl_axpy`, each double sum as in `val_evalP1`.
  set f := s.field
  have hz : (ByteArray.mk (Array.replicate s.m 0)).size = s.m := by
    change (Array.replicate s.m 0).size = s.m; simp
  rw [publicMap_eq_foldl]
  dsimp only
  rw [val_foldl_foldl_axpy _ _ _ _ _ _ _ _
      (by rw [size_foldl_foldl_axpy, size_foldl_foldl_axpy, hz]),
    val_foldl_foldl_axpy _ _ _ _ _ _ _ _ (by rw [size_foldl_foldl_axpy, hz]),
    val_foldl_foldl_axpy _ _ _ _ _ _ _ _ hz, getElem!_replicate_zero,
    show f.val 0 = 0 from BinaryField.elem_zero _, zero_add]
  simp only [dotProduct, mulVec, Finset.mul_sum, sum_map_range'_eq_sum_ite, sum_map_range'_zero]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [p1Mat, vecOf, Field.axpyTerm, Nat.zero_add, Nat.sub_zero, Fin.le_def]
    by_cases hij : i.val ≤ j.val
    · simp only [hij, ite_true, Nat.zero_le, true_and, k.isLt, Field.val_gmul]; ring
    · simp [hij]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [rectMat, vecOf, Field.axpyTerm, Nat.zero_add, Nat.sub_zero, Nat.zero_le,
      true_and, k.isLt, ite_true, Field.val_gmul]
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [p3Mat, vecOf, Field.axpyTerm, Nat.zero_add, Nat.sub_zero, Fin.le_def]
    by_cases hij : i.val ≤ j.val
    · simp only [hij, ite_true, Nat.zero_le, true_and, k.isLt, Field.val_gmul]; ring
    · simp [hij]

end Shape

end UOV
