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

/-- The product table of a field: entry `256 a + b` is `a · b` (zero outside the field). -/
def Field.buildMulTable (f : Field) : ByteArray := Id.run do
  let F := f.binaryField
  let size := 2 ^ F.bits
  let mut t := ByteArray.mk (Array.replicate 65536 0)
  for a in [0:size] do
    for b in [0:size] do
      t := t.set! (256 * a + b) (F.mul a b).toUInt8
  return t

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

/-- Unpack a byte string into elements, one per byte. -/
def Field.unpack (f : Field) (b : ByteArray) : ByteArray := match f with
  | .gf256 => b
  | .gf16 => Id.run do
    let mut out := ByteArray.emptyWithCapacity (2 * b.size)
    for i in [0:b.size] do
      let x := b[i]!
      out := (out.push (x &&& 0xf)).push (x >>> 4)
    return out

/-- Pack elements (one per byte) into the reference's byte string. -/
def Field.pack (f : Field) (e : ByteArray) : ByteArray := match f with
  | .gf256 => e
  | .gf16 => Id.run do
    let mut out := ByteArray.emptyWithCapacity (e.size / 2)
    for i in [0:e.size / 2] do
      out := out.push (e[2 * i]! ||| (e[2 * i + 1]! <<< 4))
    return out

/-- Add `c` times `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def axpy (t : ByteArray) (acc : ByteArray) (accOff : Nat) (c : UInt8)
    (x : ByteArray) (xOff len : Nat) : ByteArray := Id.run do
  if c == 0 then return acc
  let row := 256 * c.toNat
  let mut a := acc
  for k in [0:len] do
    a := a.set! (accOff + k) (a[accOff + k]! ^^^ t[row + x[xOff + k]!.toNat]!)
  return a

/-- Add `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    ByteArray := Id.run do
  let mut a := acc
  for k in [0:len] do
    a := a.set! (accOff + k) (a[accOff + k]! ^^^ x[xOff + k]!)
  return a

/-- The offset of entry `(i, j)`, `i ≤ j`, of an upper-triangular `d × d` matrix stored row
by row, counted in entries. -/
@[inline] def triIndex (d i j : Nat) : Nat := i * d - i * (i - 1) / 2 + (j - i)

end UOV
