/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.KeyGen

/-!
# Signing

The reference's signing (`ov_sign`), executable on byte arrays. With the target
`y = SHAKE256(M ‖ salt)` (its first `m` elements), each attempt `ctr = 0, 1, …, 255` draws the
vinegar vector `x_v = SHAKE256(M ‖ salt ‖ sk_seed ‖ ctr)` and solves the `m × m` linear system
`(x_vᵀ Sₖ) x = yₖ - x_vᵀ P₁ₖ x_v` (Gaussian elimination, `solve`); the first attempt whose
system is nonsingular gives the signature `(x_v + O x, x) ‖ salt`. Every attempt keeps the same
salt: only the vinegar is redrawn.

A nonsingular system has exactly one solution, so the signature does not depend on how the
elimination is carried out; `solve` only has to decide singularity correctly.
-/

@[expose] public section

namespace UOV

open VCVio.Algorithms Assay.Kat.Bytes

/-- The inverse of a field element by the product table (zero for zero). -/
def ginv (t : ByteArray) (a : UInt8) : UInt8 := Id.run do
  for b in [1:256] do
    if gmul t a b.toUInt8 == 1 then return b.toUInt8
  return 0

/-- Solve the `n × n` system `A x = r` over the field of the product table `t`, with `A`
given by its columns (`A[i][j]` at `a[j n + i]`): the solution if `A` is nonsingular, `none`
otherwise. Gauss–Jordan elimination with the first nonzero pivot of each column. -/
def solve (t : ByteArray) (n : Nat) (a r : ByteArray) : Option ByteArray := Id.run do
  -- The augmented matrix row by row, `n + 1` entries per row.
  let w := n + 1
  let mut mat := ByteArray.mk (Array.replicate (n * w) 0)
  for i in [0:n] do
    for j in [0:n] do
      mat := mat.set! (i * w + j) a[j * n + i]!
    mat := mat.set! (i * w + n) r[i]!
  for c in [0:n] do
    -- Find a pivot in column `c` at or below row `c`.
    let mut piv := n
    for i in [c:n] do
      if piv == n && mat[i * w + c]! != 0 then piv := i
    if piv == n then return none
    if piv != c then
      for j in [0:w] do
        let x := mat[c * w + j]!
        mat := mat.set! (c * w + j) mat[piv * w + j]!
        mat := mat.set! (piv * w + j) x
    let inv := ginv t mat[c * w + c]!
    for j in [0:w] do
      mat := mat.set! (c * w + j) (gmul t inv mat[c * w + j]!)
    for i in [0:n] do
      if i != c then
        let f := mat[i * w + c]!
        if f != 0 then
          for j in [0:w] do
            mat := mat.set! (i * w + j) (mat[i * w + j]! ^^^ gmul t f mat[c * w + j]!)
  let mut x := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    x := x.push mat[i * w + n]!
  return some x

namespace Shape

variable (s : Shape)

/-- The value `(x_vᵀ P₁ₖ x_v)ₖ` of `P₁` at the vinegar vector (`m` elements). -/
def evalP1 (p1 vin : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, m) := (s.v, s.m)
  let mut acc := ByteArray.mk (Array.replicate m 0)
  for i in [0:v] do
    for k in [i:v] do
      acc := axpy t acc 0 (gmul t vin[i]! vin[k]!) p1 (triIndex v i k * m) m
  return acc

/-- The linear system's matrix: column `j` is `(x_vᵀ Sₖ)_j` over `k` (`o` columns of `m`). -/
def linearSystem (sMat vin : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, o, m) := (s.v, s.m, s.m)
  let mut acc := ByteArray.mk (Array.replicate (o * m) 0)
  for i in [0:v] do
    for j in [0:o] do
      acc := axpy t acc (j * m) vin[i]! sMat ((i * o + j) * m) m
  return acc

/-- The vinegar vector of attempt `ctr`: `SHAKE256(M ‖ salt ‖ sk_seed ‖ ctr)`, unpacked. -/
def vinegar (msg salt skSeed : ByteArray) (ctr : Nat) : ByteArray :=
  s.field.unpack (Keccak.shake256 (msg ++ salt ++ skSeed ++ ⟨#[ctr.toUInt8]⟩)
    (s.vecBytes s.v))

/-- The target `SHAKE256(M ‖ salt)`, its first `m` elements' bytes. -/
def digest (msg salt : ByteArray) : ByteArray := Keccak.shake256 (msg ++ salt) (s.vecBytes s.m)

/-- `L x` for the linear system `L` given by its columns (`L[k][j]` at `j m + k`): the sum of
`x_j` times column `j`. -/
def applySystem (l x : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let m := s.m
  let mut acc := ByteArray.mk (Array.replicate m 0)
  for j in [0:m] do
    acc := axpy t acc 0 x[j]! l (j * m) m
  return acc

/-- Whether `x` is a solution of `L x = r` with `m` elements of the field (bytes below
`2^bits`). -/
def solves (l x r : ByteArray) : Bool :=
  x.size == s.m && s.field.isReduced x && s.applySystem l x == r

/-- The signature's vector part `(x_v + O x, x)`, `O` stored column by column. -/
def signatureVector (o vin x : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let v := s.v
  let mut wv := vin
  for j in [0:s.m] do
    wv := axpy t wv 0 x[j]! o (j * v) v
  return wv ++ x

/-- One attempt of signing, with vinegar counter `ctr`: the signature `(x_v + O x, x) ‖ salt`
if the linear system has a solution `x`. Gauss–Jordan elimination's output is checked
(`solves`) before it is used, so correctness needs no theorem about the elimination. -/
def signAttempt (skSeed o p1 sMat msg salt : ByteArray) (ctr : Nat) : Option ByteArray :=
  let y := s.field.unpack (s.digest msg salt)
  let vin := s.vinegar msg salt skSeed ctr
  let r := addInto (s.evalP1 p1 vin) 0 y 0 s.m
  let l := s.linearSystem sMat vin
  match solve s.field.mulTable s.m l r with
  | none => none
  | some x =>
    if s.solves l x r then some (s.field.pack (s.signatureVector o vin x) ++ salt) else none

/-- Sign with the secret seed, `O` and `P₁` (unpacked, as in `Expanded`) and `S` (unpacked,
`v × o` entries): the first of the 256 vinegar counters whose linear system is nonsingular
gives the signature `(x_v + O x, x) ‖ salt`; `none` if there is none. -/
def signWith (skSeed o p1 sMat msg salt : ByteArray) : Option ByteArray :=
  (List.range 256).findSome? (s.signAttempt skSeed o p1 sMat msg salt)

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- Sign `msg` with the secret key `sk` (in the parameter set's format) and the salt. The
compressed secret key is expanded first (the reference's `ov_expand_and_sign`). -/
def sign (sk msg salt : ByteArray) : Option ByteArray :=
  let s := p.shape
  match p.format with
  | .pkcSkc =>
    let e := s.expand sk
    s.signWith sk e.o e.p1 (s.sMat e (s.p1OPlusP2 e)) msg salt
  | _ =>
    let o0 := skSeedBytes
    let o1 := o0 + s.oBytes
    let o2 := o1 + s.p1Bytes
    let o3 := o2 + s.p2Bytes
    s.signWith (sk.extract 0 o0) (s.field.unpack (sk.extract o0 o1))
      (s.field.unpack (sk.extract o1 o2)) (s.field.unpack (sk.extract o2 o3)) msg salt

end ParamSet

end UOV
