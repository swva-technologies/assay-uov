/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import Assay.BinaryField.Moduli
public import UOV.Parameters

/-!
# Field elements and vectors

UOV computes over `GF(16)` (modulo `x^4 + x + 1`) or `GF(256)` (modulo `x^8 + x^4 + x^3 + x + 1`,
AES's field). The model keeps one element per byte (*unpacked*); the reference's byte strings
pack `GF(16)` elements two to a byte, element `2i` in the low nibble of byte `i`
(`unpack`, `pack`).

Products come from a table built from Assay's binary-field arithmetic (`mulTable`), and the
reference's batched operations reduce to `axpy`: add `c` times a vector into a slice.
-/

@[expose] public section

namespace UOV

/-- Assay's binary field of each base field: `field4` (`x^4 + x + 1`) or `field8` (AES's
modulus), both proved irreducible there. -/
def Field.binaryField : Field → Assay.BinaryField
  | .gf16 => Assay.BinaryField.field4
  | .gf256 => Assay.BinaryField.field8

/-- The product table of a field: entry `256 a + b` is Assay's product `a · b`, for every pair
of bytes (bytes beyond the field are read as polynomials and reduced). -/
def Field.buildMulTable (f : Field) : ByteArray :=
  ⟨Array.ofFn (n := 65536) fun i => (f.binaryField.mul (i.val / 256) (i.val % 256)).toUInt8⟩

/-- The product table of `GF(16)`. -/
def mulTable16 : ByteArray := Field.buildMulTable .gf16

/-- The product table of `GF(256)`. -/
def mulTable256 : ByteArray := Field.buildMulTable .gf256

/-- The product table of a field. -/
def Field.mulTable : Field → ByteArray
  | .gf16 => mulTable16
  | .gf256 => mulTable256

/-- The product of two elements, by the table. -/
@[inline] def gmul (t : ByteArray) (a b : UInt8) : UInt8 := t[256 * a.toNat + b.toNat]!

/-- Unpack a byte string into elements, one per byte (`GF(16)`: low nibble first). -/
def Field.unpack (f : Field) (b : ByteArray) : ByteArray := match f with
  | .gf256 => b
  | .gf16 => ⟨Array.ofFn (n := 2 * b.size) fun j =>
      if j.val % 2 = 0 then b[j.val / 2]! &&& 0xf else b[j.val / 2]! >>> 4⟩

/-- Pack elements (one per byte) into the reference's byte string. -/
def Field.pack (f : Field) (e : ByteArray) : ByteArray := match f with
  | .gf256 => e
  | .gf16 => ⟨Array.ofFn (n := e.size / 2) fun i => e[2 * i.val]! ||| (e[2 * i.val + 1]! <<< 4)⟩

/-- Whether every byte is an element of the field (below `2^bits`). -/
def Field.isReduced (f : Field) (a : ByteArray) : Bool := match f with
  | .gf256 => true
  | .gf16 => a.data.all (· < 16)

/-- Replace `a[off + k]` by `g k a[off + k]` for `k < len`. -/
@[inline] def pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8) : ByteArray :=
  Nat.fold len (fun k _ acc => acc.set! (off + k) (g k acc[off + k]!)) a

/-- Add `c` times `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def axpy (t : ByteArray) (acc : ByteArray) (accOff : Nat) (c : UInt8)
    (x : ByteArray) (xOff len : Nat) : ByteArray :=
  if c == 0 then acc else
  let row := 256 * c.toNat
  pointwise acc accOff len fun k e => e ^^^ t[row + x[xOff + k]!.toNat]!

/-- Add `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    ByteArray :=
  pointwise acc accOff len fun k e => e ^^^ x[xOff + k]!

/-- The offset of entry `(i, j)`, `i ≤ j`, of an upper-triangular `d × d` matrix stored row
by row, counted in entries. -/
@[inline] def triIndex (d i j : Nat) : Nat := i * d - i * (i - 1) / 2 + (j - i)

end UOV
