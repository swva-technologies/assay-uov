/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Field
public import Assay.Kat.Bytes

/-!
# The field operations as field arithmetic (proofs)

A byte `b` stands for the element `val f b` of `F₂[x] / (modulus)`, Assay's quotient ring of the
base field (`Assay.BinaryField.elem`). XOR of bytes is addition (`val_xor`) and the product
table computes the product (`val_gmul`), for every pair of bytes. The byte loops `pointwise`,
`axpy` and `addInto` change only their slice (`getElem!_pointwise`), and `axpy` adds a multiple
of a vector (`val_axpy`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Kat.Bytes

/-- The quotient ring `F₂[x] / (modulus)` of a base field. -/
abbrev Field.K (f : Field) : Type := AdjoinRoot f.binaryField.modulus

/-- The base fields' moduli are well formed. -/
theorem Field.wellFormed (f : Field) : f.binaryField.WellFormed := by
  cases f
  · exact BinaryField.field4_wellFormed
  · exact BinaryField.field8_wellFormed

/-- The element a byte stands for. -/
noncomputable def Field.val (f : Field) (b : UInt8) : f.K := f.binaryField.elem b.toNat

/-- XOR of bytes is addition. -/
theorem Field.val_xor (f : Field) (a b : UInt8) : f.val (a ^^^ b) = f.val a + f.val b := by
  simp [Field.val, UInt8.toNat_xor, BinaryField.elem_xor]

/-- The zero byte is zero. -/
@[simp] theorem Field.val_zero (f : Field) : f.val 0 = 0 := by
  simp [Field.val, BinaryField.elem_zero]

/-- The base fields have at most `2^8` elements. -/
theorem Field.bits_le (f : Field) : f.binaryField.bits ≤ 8 := by
  cases f <;> decide

/-- Products in the base field fit in a byte. -/
theorem Field.mul_lt_256 (f : Field) (a b : Nat) : f.binaryField.mul a b < 256 :=
  lt_of_lt_of_le (f.binaryField.mul_lt f.wellFormed a b)
    (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) f.bits_le)

/-- Entry `256 a + b` of the built table. -/
theorem Field.getElem!_buildMulTable (f : Field) (a b : UInt8) :
    f.buildMulTable[256 * a.toNat + b.toNat]! = (f.binaryField.mul a.toNat b.toNat).toUInt8 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hi : 256 * a.toNat + b.toNat < 65536 := by omega
  rw [Field.buildMulTable, getElem!_mk_ofFn _ _ hi]
  dsimp only
  congr 2 <;> omega

/-- The table of a field is its built table. -/
theorem Field.mulTable_eq (f : Field) : f.mulTable = f.buildMulTable := by
  cases f <;> rfl

/-- **The product table computes the product.** -/
theorem Field.val_gmul (f : Field) (a b : UInt8) :
    f.val (gmul f.mulTable a b) = f.val a * f.val b := by
  rw [gmul, f.mulTable_eq, f.getElem!_buildMulTable, Field.val, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (f.mul_lt_256 _ _), BinaryField.elem_mul _ f.wellFormed]
  rfl

/-- `pointwise` keeps the size. -/
@[simp] theorem size_pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8) :
    (pointwise a off len g).size = a.size := by
  induction len with
  | zero => simp [pointwise]
  | succ n ih => simp only [pointwise, Nat.fold_succ] at ih ⊢; simp [ih]

/-- **`pointwise` changes exactly its slice.** -/
theorem getElem!_pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8)
    (h : off + len ≤ a.size) (j : Nat) :
    (pointwise a off len g)[j]! = if off ≤ j ∧ j < off + len then g (j - off) a[j]! else a[j]! := by
  -- Induction on the length: step `n` writes entry `off + n`, untouched before.
  induction len generalizing j with
  | zero => simp [pointwise]
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [pointwise, Nat.fold_succ] at ih' ⊢
    have hs :
        off + n < (Nat.fold n (fun k _ acc => acc.set! (off + k) (g k acc[off + k]!)) a).size := by
      have := size_pointwise a off n g; simp only [pointwise] at this; omega
    rw [ByteArray.getElem!_set! _ _ _ _ hs, ih' (off + n), ih' j]
    by_cases hj : off + n = j
    · subst hj; simp
    · simp only [hj, ite_false]
      by_cases h1 : off ≤ j ∧ j < off + n
      · simp [h1, show off ≤ j ∧ j < off + (n + 1) from ⟨h1.1, by omega⟩]
      · have : ¬ (off ≤ j ∧ j < off + (n + 1)) := by omega
        simp [h1, this]

/-- `axpy` keeps the size. -/
@[simp] theorem size_axpy (t acc : ByteArray) (accOff : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) : (axpy t acc accOff c x xOff len).size = acc.size := by
  unfold axpy; split <;> simp

/-- **`axpy` adds `c` times the vector**, entry by entry. -/
theorem Field.val_axpy (f : Field) (acc : ByteArray) (accOff : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) (h : accOff + len ≤ acc.size) (j : Nat) :
    f.val (axpy f.mulTable acc accOff c x xOff len)[j]! =
      if accOff ≤ j ∧ j < accOff + len then
        f.val acc[j]! + f.val c * f.val x[xOff + (j - accOff)]!
      else f.val acc[j]! := by
  -- Zero coefficients leave the array; otherwise each entry gains one table product.
  unfold axpy
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [beq_iff_eq, hc, ite_false]
    rw [getElem!_pointwise _ _ _ _ h]
    split
    · rw [f.val_xor, ← f.val_gmul]; rfl
    · rfl

/-- `addInto` keeps the size. -/
@[simp] theorem size_addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    (addInto acc accOff x xOff len).size = acc.size := by
  simp [addInto]

/-- **`addInto` adds the vector**, entry by entry. -/
theorem Field.val_addInto (f : Field) (acc : ByteArray) (accOff : Nat) (x : ByteArray)
    (xOff len : Nat) (h : accOff + len ≤ acc.size) (j : Nat) :
    f.val (addInto acc accOff x xOff len)[j]! =
      if accOff ≤ j ∧ j < accOff + len then f.val acc[j]! + f.val x[xOff + (j - accOff)]!
      else f.val acc[j]! := by
  rw [addInto, getElem!_pointwise _ _ _ _ h]
  split
  · exact f.val_xor _ _
  · rfl

end UOV
