/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Folds
public import UOV.Sign

/-!
# Reduced bytes and nibble packing (proofs)

A byte array is reduced when every byte is an element of the field, below `2^bits` (always
for `GF(256)`, below `16` for `GF(16)`). The field operations keep arrays reduced
(`reduced_axpy`, `reduced_addInto`), unpacking gives reduced arrays (`reduced_unpack`), and on
reduced arrays `Field.val` is injective (`val_inj`), so equal values are equal bytes. Packing
undoes unpacking (`pack_unpack`), and unpacking undoes packing on reduced arrays of even length
(`unpack_pack`).
-/

@[expose] public section

namespace UOV

open Assay Assay.Kat.Bytes

/-- Every byte of `a` is an element of the field: below `2^bits`. -/
def Field.Reduced (f : Field) (a : ByteArray) : Prop :=
  ∀ j : Nat, (a[j]! : UInt8).toNat < 2 ^ f.binaryField.bits

/-- Every array is reduced for `GF(256)`. -/
theorem reduced_gf256 (a : ByteArray) : Field.gf256.Reduced a := fun j => (a[j]! : UInt8).toNat_lt

/-- An array of zeros is reduced. -/
theorem Field.reduced_replicate (f : Field) (n : Nat) :
    f.Reduced (ByteArray.mk (Array.replicate n 0)) := by
  intro j
  have : (ByteArray.mk (Array.replicate n 0))[j]! = 0 := by
    by_cases h : j < n
    · rw [getElem!_pos (ByteArray.mk (Array.replicate n 0)) j
        (by change j < (Array.replicate n 0).size; simpa using h)]
      simp [ByteArray.getElem_eq_getElem_data]
    · rw [getElem!_neg (ByteArray.mk (Array.replicate n 0)) j
        (by change ¬ j < (Array.replicate n 0).size; simpa using h)]; rfl
  rw [this]
  exact Nat.two_pow_pos _

/-- Products by the table are reduced. -/
theorem Field.toNat_gmul_lt (f : Field) (a b : UInt8) :
    (gmul f.mulTable a b).toNat < 2 ^ f.binaryField.bits := by
  rw [gmul, f.mulTable_eq, f.getElem!_buildMulTable, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (f.mul_lt_256 _ _)]
  exact BinaryField.mul_lt _ f.wellFormed _ _

/-- `axpy` keeps an array reduced. -/
theorem Field.reduced_axpy (f : Field) {acc : ByteArray} (off : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) (h : off + len ≤ acc.size) (hacc : f.Reduced acc) :
    f.Reduced (axpy f.mulTable acc off c x xOff len) := by
  intro j
  unfold axpy
  split
  · exact hacc j
  · rw [getElem!_pointwise _ _ _ _ h]
    split
    · exact uint8_toNat_xor_lt (hacc j) (f.toNat_gmul_lt c _)
    · exact hacc j

/-- `addInto` of reduced arrays is reduced. -/
theorem Field.reduced_addInto (f : Field) {acc : ByteArray} (off : Nat) {x : ByteArray}
    (xOff len : Nat) (h : off + len ≤ acc.size) (hacc : f.Reduced acc) (hx : f.Reduced x) :
    f.Reduced (addInto acc off x xOff len) := by
  intro j
  rw [addInto, getElem!_pointwise _ _ _ _ h]
  split
  · exact uint8_toNat_xor_lt (hacc j) (hx _)
  · exact hacc j

/-- **`val` is injective on reduced bytes.** -/
theorem Field.val_inj (f : Field) {a b : UInt8} (ha : a.toNat < 2 ^ f.binaryField.bits)
    (hb : b.toNat < 2 ^ f.binaryField.bits) (h : f.val a = f.val b) : a = b :=
  UInt8.toNat_inj.mp (BinaryField.elem_inj _ f.wellFormed ha hb h)

/-- Unpacking gives a reduced array. -/
theorem Field.reduced_unpack (f : Field) (b : ByteArray) : f.Reduced (f.unpack b) := by
  cases f
  · intro j
    show (Field.unpack .gf16 b)[j]!.toNat < 16
    by_cases hj : j < 2 * b.size
    · simp only [Field.unpack]
      rw [getElem!_mk_ofFn _ _ hj]
      dsimp only
      split
      · exact (uint8_nibbles_lt _).1
      · exact (uint8_nibbles_lt _).2
    · rw [getElem!_neg _ j (by
        change ¬ j < (Array.ofFn (n := 2 * b.size) _).size; simpa using hj)]
      decide
  · exact reduced_gf256 _

/-- The size of an unpacked array: two elements per byte for `GF(16)`. -/
theorem Field.size_unpack (f : Field) (b : ByteArray) :
    (f.unpack b).size = match f with | .gf16 => 2 * b.size | .gf256 => b.size := by
  cases f
  · change (Array.ofFn (n := 2 * b.size) _).size = _; simp
  · rfl

/-- The size of a packed array: one byte per two elements for `GF(16)`. -/
theorem Field.size_pack (f : Field) (e : ByteArray) :
    (f.pack e).size = match f with | .gf16 => e.size / 2 | .gf256 => e.size := by
  cases f
  · change (Array.ofFn (n := e.size / 2) _).size = _; simp
  · rfl

/-- **Packing undoes unpacking.** -/
theorem Field.pack_unpack (f : Field) (b : ByteArray) : f.pack (f.unpack b) = b := by
  cases f
  · refine ext_getElem! (by rw [Field.size_pack, Field.size_unpack]; simp) ?_
    intro j hj
    have hs : (Field.unpack .gf16 b).size = 2 * b.size := Field.size_unpack _ _
    rw [Field.size_pack, hs] at hj
    simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by decide)] at hj
    simp only [Field.pack]
    rw [getElem!_mk_ofFn _ _ (by rw [hs]; omega)]
    dsimp only
    simp only [Field.unpack]
    rw [getElem!_mk_ofFn _ _ (by omega), getElem!_mk_ofFn _ _ (by omega)]
    dsimp only
    have h1 : 2 * j % 2 = 0 := by omega
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    have h3 : 2 * j / 2 = j := by omega
    have h4 : (2 * j + 1) / 2 = j := by omega
    simp only [h1, h2, h3, h4, ite_true, show ¬ (1 = 0) from by decide, ite_false]
    exact uint8_nibbles_join _
  · rfl

/-- **Unpacking undoes packing** on reduced arrays (of even length for `GF(16)`). -/
theorem Field.unpack_pack (f : Field) (e : ByteArray) (he : f.Reduced e)
    (hev : f = .gf16 → e.size % 2 = 0) : f.unpack (f.pack e) = e := by
  cases f
  · have hev := hev rfl
    have hs : (Field.pack .gf16 e).size = e.size / 2 := Field.size_pack _ _
    refine ext_getElem! (by rw [Field.size_unpack]; simp only [hs]; omega) ?_
    intro j hj
    rw [Field.size_unpack] at hj
    simp only [hs] at hj
    simp only [Field.unpack]
    rw [getElem!_mk_ofFn _ _ (by rw [hs]; omega)]
    dsimp only
    simp only [Field.pack]
    rw [getElem!_mk_ofFn _ _ (by omega)]
    dsimp only
    have ha := he (2 * (j / 2))
    have hb := he (2 * (j / 2) + 1)
    simp only [show Field.gf16.binaryField.bits = 4 from rfl] at ha hb
    have hsplit := uint8_nibbles_split ⟨_, ha⟩ ⟨_, hb⟩
    simp only [UInt8.ofNat_toNat] at hsplit
    split
    · rw [hsplit.1, show 2 * (j / 2) = j by omega]
    · rw [hsplit.2, show 2 * (j / 2) + 1 = j by omega]
  · rfl

/-- `isReduced` decides `Reduced`. -/
theorem Field.reduced_of_isReduced (f : Field) (a : ByteArray) (h : f.isReduced a = true) :
    f.Reduced a := by
  cases f
  · intro j
    show (a[j]!).toNat < 16
    simp only [Field.isReduced, Array.all_eq_true] at h
    by_cases hj : j < a.size
    · rw [getElem!_pos a j hj]
      have := h j hj
      simp only [decide_eq_true_eq] at this
      exact this
    · rw [getElem!_neg a j hj]; decide
  · exact reduced_gf256 _

end UOV
