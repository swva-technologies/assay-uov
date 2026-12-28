/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.FieldModel
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Assay.BinaryField.Words
public import Assay.Kat.Bytes

/-!
# Loops of `axpy` as sums (proofs)

The reference's matrix products are nested loops that add multiples of vectors into slices of an
accumulator. A loop whose every step adds a term `G b j` to entry `j` adds the sum of the terms
(`val_foldl_add`); for `axpy` the term is `axpyTerm`, zero outside the written slice. Sums over
`List.range'` are then finite sums (`sum_map_range'`, `sum_map_range'_eq_sum_ite`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Kat.Bytes

/-- What `axpy` adds to entry `j`: `c · x[xOff + (j - off)]` inside the slice, zero outside. -/
noncomputable def Field.axpyTerm (f : Field) (off : Nat) (c : UInt8) (x : ByteArray)
    (xOff len j : Nat) : f.K :=
  if off ≤ j ∧ j < off + len then f.val c * f.val x[xOff + (j - off)]! else 0

/-- `axpy` adds `axpyTerm` to every entry. -/
theorem Field.val_axpy_eq_add (f : Field) (acc : ByteArray) (off : Nat) (c : UInt8)
    (x : ByteArray) (xOff len : Nat) (h : off + len ≤ acc.size) (j : Nat) :
    f.val (axpy f.mulTable acc off c x xOff len)[j]! =
      f.val acc[j]! + f.axpyTerm off c x xOff len j := by
  rw [f.val_axpy _ _ _ _ _ _ h, Field.axpyTerm]
  split <;> simp

/-- What `addInto` adds to entry `j`: `x[xOff + (j - off)]` inside the slice, zero outside. -/
noncomputable def Field.addTerm (f : Field) (off : Nat) (x : ByteArray) (xOff len j : Nat) :
    f.K :=
  if off ≤ j ∧ j < off + len then f.val x[xOff + (j - off)]! else 0

/-- `addInto` adds `addTerm` to every entry. -/
theorem Field.val_addInto_eq_add (f : Field) (acc : ByteArray) (off : Nat) (x : ByteArray)
    (xOff len : Nat) (h : off + len ≤ acc.size) (j : Nat) :
    f.val (addInto acc off x xOff len)[j]! = f.val acc[j]! + f.addTerm off x xOff len j := by
  rw [f.val_addInto _ _ _ _ _ h, Field.addTerm]
  split <;> simp

/-- **A fold of steps that each add a term adds their sum.** If step `b` keeps the size and,
on accumulators of size `N`, for every `b ∈ l`, adds `G b j` to entry `j`, the fold adds
`∑_{b ∈ l} G b j`. -/
theorem Field.val_foldl_add {β : Type*} (f : Field) (step : β → ByteArray → ByteArray)
    (G : β → Nat → f.K) (N : Nat) (hsize : ∀ b acc, (step b acc).size = acc.size)
    (l : List β)
    (hstep : ∀ b ∈ l, ∀ acc, acc.size = N → ∀ j, f.val (step b acc)[j]! = f.val acc[j]! + G b j)
    (acc : ByteArray) (hacc : acc.size = N) (j : Nat) :
    f.val (l.foldl (fun a b => step b a) acc)[j]! = f.val acc[j]! + (l.map (G · j)).sum := by
  -- Induction on the list, the accumulator generalized; each step keeps the size `N`.
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih (fun b' hb' => hstep b' (List.mem_cons_of_mem _ hb'))
      _ (by rw [hsize, hacc]), hstep b (List.mem_cons_self ..) acc hacc, List.map_cons,
      List.sum_cons, add_assoc]

end UOV
