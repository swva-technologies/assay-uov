/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Parameters
public import UOV.Field
public import Assay.Kat.Bytes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

/-!
# Storage layouts (proofs)

The reference stores matrices entry by entry, each entry a block of `m` coordinates: rectangular
matrices row by row, upper-triangular ones row by row from the diagonal (`triIndex`). Positions
of distinct triangular entries differ (`triIndex_inj`) and lie within the storage
(`triIndex_lt_triangle`); the rectangular layout's facts are Assay's
(`Assay.Kat.Bytes.mul_add_inj`, `mul_add_lt_mul`, `mem_block_iff`).
-/

@[expose] public section

namespace UOV

/-- The offset of row `i` of an upper-triangular `d × d` matrix stored row by row: the rows
before it hold `d, d - 1, …, d - i + 1` entries. -/
def triRow (d : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => triRow d i + (d - i)

/-- Twice the row offset: `2 · triRow d i = 2 i d - i (i - 1)`. -/
theorem two_mul_triRow {d i : Nat} (h : i ≤ d) : 2 * triRow d i + i * (i - 1) = 2 * i * d := by
  induction i with
  | zero => simp [triRow]
  | succ i ih =>
    have ih := ih (by omega)
    simp only [triRow]
    rcases i with _ | i
    · simp; omega
    · simp only [Nat.add_sub_cancel] at ih ⊢
      zify [show i + 1 ≤ d by omega] at ih ⊢
      nlinarith [ih]

/-- The reference's closed form is the row offset plus the column within the row. -/
theorem triIndex_eq {d i j : Nat} (h : i ≤ d) : triIndex d i j = triRow d i + (j - i) := by
  have h2 := two_mul_triRow h
  have heven : i * (i - 1) % 2 = 0 := by
    rcases Nat.even_mul_pred_self i with ⟨r, hr⟩; omega
  unfold triIndex
  have : i * (i - 1) / 2 * 2 = i * (i - 1) := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero heven)
  have hm : 2 * (i * d) = 2 * i * d := by ring
  omega

/-- Row offsets increase. -/
theorem triRow_mono {d a b : Nat} (h : a ≤ b) : triRow d a ≤ triRow d b := by
  induction b with
  | zero => simp at h; subst h; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · rfl
    · simp only [triRow]; have := ih (by omega); omega

/-- An entry of row `a` lies before row `a + 1`. -/
theorem triIndex_lt_triRow_succ {d a b : Nat} (hab : a ≤ b) (hb : b < d) :
    triIndex d a b < triRow d (a + 1) := by
  rw [triIndex_eq (by omega)]; simp only [triRow]; omega

/-- **Distinct upper-triangular entries have distinct offsets.** -/
theorem triIndex_inj {d a b a' b' : Nat} (hab : a ≤ b) (hb : b < d) (hab' : a' ≤ b')
    (hb' : b' < d) (h : triIndex d a b = triIndex d a' b') : a = a' ∧ b = b' := by
  have e1 := triIndex_eq (j := b) (show a ≤ d by omega)
  have e2 := triIndex_eq (j := b') (show a' ≤ d by omega)
  have l1 := triIndex_lt_triRow_succ hab hb
  have l2 := triIndex_lt_triRow_succ hab' hb'
  rcases lt_trichotomy a a' with h' | rfl | h'
  · have := triRow_mono (d := d) (show a + 1 ≤ a' by omega); omega
  · omega
  · have := triRow_mono (d := d) (show a' + 1 ≤ a by omega); omega

/-- The `d` rows hold `triangle d = d (d + 1) / 2` entries. -/
theorem triRow_self (d : Nat) : triRow d d = triangle d := by
  have h2 := two_mul_triRow (le_refl d)
  unfold triangle
  rcases d with _ | d
  · rfl
  · simp only [Nat.add_sub_cancel] at h2
    have : (d + 1) * (d + 1 + 1) = 2 * triRow (d + 1) (d + 1) := by
      zify at h2 ⊢; nlinarith [h2]
    omega

/-- Every upper-triangular entry lies within the `triangle d` entries. -/
theorem triIndex_lt_triangle {d a b : Nat} (hab : a ≤ b) (hb : b < d) :
    triIndex d a b < triangle d :=
  lt_of_lt_of_le (triIndex_lt_triRow_succ hab hb)
    (triRow_self d ▸ triRow_mono (by omega))
end UOV
