/-
  assay-uov - a Lean model of the UOV signature scheme
  SPDX-License-Identifier: MIT
-/

module
public import UOV.Correctness
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Field vectors as packed bytes

The base field of a parameter set has `2^bits` elements, one per reduced byte (`Field.elemEquiv`);
vectors of `d` elements correspond one to one with their packed byte strings
(`Shape.vecEquiv`), for an even `d` over `GF(16)`. Uniform vectors are therefore uniform packed
strings, which is how the salted signer's draws match the simulator's.
-/

@[expose] public section

namespace UOV

open Assay Matrix Assay.Kat.Bytes

namespace Field

variable (f : Field)

/-- **The field's elements are the numbers below `2^bits`.** -/
noncomputable def elemEquiv : Fin (2 ^ f.binaryField.bits) ≃ f.K :=
  Equiv.ofBijective _ (BinaryField.elem_bijective _ f.wellFormed)

/-- The field is finite. -/
noncomputable instance : Fintype f.K := Fintype.ofEquiv _ f.elemEquiv

/-- Uniform field elements: uniform numbers below `2^bits`. -/
noncomputable instance : SampleableType f.K :=
  letI : NeZero (2 ^ f.binaryField.bits) := ⟨by positivity⟩
  SampleableType.ofEquiv f.elemEquiv

/-- The reduced byte of a field element. -/
noncomputable def toByte (a : f.K) : UInt8 := UInt8.ofNat (f.elemEquiv.symm a).val

/-- The byte of an element is reduced. -/
theorem toNat_toByte_lt (a : f.K) : (f.toByte a).toNat < 2 ^ f.binaryField.bits := by
  have h := (f.elemEquiv.symm a).isLt
  have : 2 ^ f.binaryField.bits ≤ 256 := by
    have := f.bits_le
    calc 2 ^ f.binaryField.bits ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) this
      _ = 256 := rfl
  rw [toByte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact h

/-- **A byte read back is the element.** -/
theorem val_toByte (a : f.K) : f.val (f.toByte a) = a := by
  have h := f.toNat_toByte_lt a
  have hv : (f.toByte a).toNat = (f.elemEquiv.symm a).val := by
    have : 2 ^ f.binaryField.bits ≤ 256 := by
      have := f.bits_le
      calc 2 ^ f.binaryField.bits ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) this
        _ = 256 := rfl
    rw [toByte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by have := (f.elemEquiv.symm a).isLt; omega)]
  rw [Field.val, hv]
  exact f.elemEquiv.apply_symm_apply a

/-- The array of the bytes of a vector. -/
noncomputable def elems {d : ℕ} (w : Fin d → f.K) : ByteArray :=
  ⟨Array.ofFn fun i => f.toByte (w i)⟩

/-- An array of `d` bytes. -/
theorem size_elems {d : ℕ} (w : Fin d → f.K) : (f.elems w).size = d := by
  change (Array.ofFn _).size = d; simp

/-- Entry `i` of the array is the byte of `w i`. -/
theorem getElem!_elems {d : ℕ} (w : Fin d → f.K) (i : Fin d) :
    (f.elems w)[i.val]! = f.toByte (w i) := by
  rw [getElem!_pos (f.elems w) i.val (by rw [size_elems]; exact i.isLt)]
  simp [elems, ByteArray.getElem_eq_getElem_data]

/-- The array of a vector is reduced. -/
theorem reduced_elems {d : ℕ} (w : Fin d → f.K) : f.Reduced (f.elems w) := by
  intro j
  by_cases hj : j < d
  · rw [f.getElem!_elems w ⟨j, hj⟩]; exact f.toNat_toByte_lt _
  · rw [getElem!_neg _ j (by rw [size_elems]; exact hj)]
    exact Nat.two_pow_pos _

end Field

namespace Shape

variable (s : Shape)

/-- The packed size of `d` elements, from the array of a vector. -/
theorem size_pack_elems {d : ℕ} (w : Fin d → s.field.K) :
    (s.field.pack (s.field.elems w)).size = s.vecBytes d := by
  rw [Field.size_pack, Field.size_elems]
  unfold vecBytes
  cases s.field <;> rfl

/-- The packed byte string of a vector of `d` elements. -/
noncomputable def packVec {d : ℕ} (w : Fin d → s.field.K) :
    {b : ByteArray // b.size = s.vecBytes d} :=
  ⟨s.field.pack (s.field.elems w), s.size_pack_elems w⟩

/-- **Vectors of `d` elements are their packed byte strings** (`d` even over `GF(16)`). -/
noncomputable def vecEquiv (d : ℕ) (hd : s.field = .gf16 → d % 2 = 0) :
    (Fin d → s.field.K) ≃ {b : ByteArray // b.size = s.vecBytes d} where
  toFun := s.packVec
  invFun b := s.vecOf (s.field.unpack b.val) 0 d
  left_inv w := by
    funext i
    simp only [vecOf, Nat.zero_add]
    rw [packVec, s.field.unpack_pack _ (s.field.reduced_elems w)
      (fun h => by rw [Field.size_elems]; exact hd h), Field.getElem!_elems, Field.val_toByte]
  right_inv b := by
    refine Subtype.ext ?_
    dsimp only
    have hu : (s.field.unpack b.val).size = d := s.size_unpack_vec _ b.2 hd
    have he : s.field.elems (s.vecOf (s.field.unpack b.val) 0 d) = s.field.unpack b.val := by
      refine s.field.eq_of_val_eq (by rw [Field.size_elems, hu]) (s.field.reduced_elems _)
        (s.field.reduced_unpack _) fun j hj => ?_
      rw [Field.size_elems] at hj
      rw [s.field.getElem!_elems _ ⟨j, hj⟩, Field.val_toByte]
      simp [vecOf]
    change s.field.pack (s.field.elems _) = _
    rw [he, Field.pack_unpack]

/-- The equivalence sends a vector to its packed string. -/
theorem vecEquiv_apply (d : ℕ) (hd : s.field = .gf16 → d % 2 = 0) (w : Fin d → s.field.K) :
    s.vecEquiv d hd w = s.packVec w := rfl

/-- Packing is injective on vectors of `d` elements (`d` even over `GF(16)`). -/
theorem packVec_injective (d : ℕ) (hd : s.field = .gf16 → d % 2 = 0) :
    Function.Injective (s.packVec (d := d)) :=
  (s.vecEquiv d hd).injective

/-- Reading the packed string back: the elements of a vector's string are its entries. -/
theorem vecOf_unpack_vecEquiv (d : ℕ) (hd : s.field = .gf16 → d % 2 = 0)
    (w : Fin d → s.field.K) :
    s.vecOf (s.field.unpack (s.vecEquiv d hd w).val) 0 d = w :=
  (s.vecEquiv d hd).left_inv w

end Shape

end UOV
