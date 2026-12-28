/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Field
public import VCVio.Algorithms.Keccak
public import VCVio.Algorithms.Rijndael

/-!
# Key generation

The reference's key generation (`generate_keypair`, `generate_keypair_pkc`), executable on
byte arrays. From the 32-byte secret seed:

1. `SHAKE256(sk_seed)` gives the 16-byte public seed and the secret matrix `O` (`o` columns of
   `v` elements);
2. AES-128 in counter mode under the public seed (`aesCtr`) gives `P₁` (`m` upper-triangular
   `v × v` matrices) and `P₂` (`m` matrices `v × o`), stored entry by entry, each entry the
   vector of its `m` coordinates;
3. `P₃ = upper(Oᵀ (P₁ O + P₂))` (`calculate_F2_P3`), and the secret key's
   `S = P₁ O + P₂ + P₁ᵀ O`.

The classic public key is `P₁ ‖ P₂ ‖ P₃`, the compressed one `pk_seed ‖ P₃`; the expanded
secret key is `sk_seed ‖ O ‖ P₁ ‖ S`, the compressed one `sk_seed`.
-/

@[expose] public section

namespace UOV

open VCVio.Algorithms

/-- The first `len` bytes of AES-128 in counter mode under `key`: block `i` encrypts twelve
zero bytes followed by `i` as a big-endian 32-bit word (the reference's `prng_gen_publicinputs`). -/
def aesCtr (key : ByteArray) (len : Nat) : ByteArray := Id.run do
  let w := Rijndael.expandKey .aes128 key
  let blocks := (len + 15) / 16
  let mut out := ByteArray.emptyWithCapacity (16 * blocks)
  for i in [0:blocks] do
    let ctr : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      (i >>> 24).toUInt8, (i >>> 16).toUInt8, (i >>> 8).toUInt8, i.toUInt8]⟩
    out := out ++ Rijndael.encryptWithSchedule .aes128 w ctr
  return out.extract 0 len

/-- The expanded secret material: the seeds, and `O`, `P₁`, `P₂` unpacked (one element per
byte). `O` is stored column by column; `P₁` and `P₂` entry by entry, each entry `m` elements. -/
structure Expanded where
  /-- The secret seed. -/
  skSeed : ByteArray
  /-- The public seed. -/
  pkSeed : ByteArray
  /-- The secret matrix's bytes as the reference stores them. -/
  oBytes : ByteArray
  /-- `P₁`'s bytes as the reference stores them. -/
  p1Bytes : ByteArray
  /-- `P₂`'s bytes as the reference stores them. -/
  p2Bytes : ByteArray
  /-- `O`, unpacked: entry `(l, j)` at `j v + l`. -/
  o : ByteArray
  /-- `P₁`, unpacked: entry `(i, k)`, `i ≤ k`, at `triIndex v i k · m`. -/
  p1 : ByteArray
  /-- `P₂`, unpacked: entry `(i, j)` at `(i o + j) · m`. -/
  p2 : ByteArray

namespace Shape

variable (s : Shape)

/-- Expand the secret seed: `SHAKE256` for the public seed and `O`, AES-128-CTR for `P₁` and
`P₂`. -/
def expand (skSeed : ByteArray) : Expanded :=
  let h := Keccak.shake256 skSeed (pkSeedBytes + s.oBytes)
  let pkSeed := h.extract 0 pkSeedBytes
  let oBytes := h.extract pkSeedBytes (pkSeedBytes + s.oBytes)
  let stream := aesCtr pkSeed (s.p1Bytes + s.p2Bytes)
  let p1Bytes := stream.extract 0 s.p1Bytes
  let p2Bytes := stream.extract s.p1Bytes (s.p1Bytes + s.p2Bytes)
  { skSeed, pkSeed, oBytes, p1Bytes, p2Bytes, o := s.field.unpack oBytes,
    p1 := s.field.unpack p1Bytes, p2 := s.field.unpack p2Bytes }

/-- `T = P₁ O + P₂` (`v × o` entries, row by row), `P₁` read as an upper-triangular matrix. -/
def p1OPlusP2 (e : Expanded) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, o, m) := (s.v, s.m, s.m)
  let mut acc := e.p2
  for i in [0:v] do
    for j in [0:o] do
      for k in [i:v] do
        acc := axpy t acc ((i * o + j) * m) e.o[j * v + k]! e.p1 (triIndex v i k * m) m
  return acc

/-- `P₃ = upper(Oᵀ T)`, `o` upper-triangular entries row by row. -/
def p3 (e : Expanded) (tMat : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, o, m) := (s.v, s.m, s.m)
  -- `X = Oᵀ T`, all `o × o` entries.
  let mut x := ByteArray.mk (Array.replicate (o * o * m) 0)
  for a in [0:o] do
    for b in [0:o] do
      for i in [0:v] do
        x := axpy t x ((a * o + b) * m) e.o[a * v + i]! tMat ((i * o + b) * m) m
  let mut out := ByteArray.mk (Array.replicate (triangle o * m) 0)
  for a in [0:o] do
    for b in [a:o] do
      let off := triIndex o a b * m
      out := addInto out off x ((a * o + b) * m) m
      if a < b then out := addInto out off x ((b * o + a) * m) m
  return out

/-- `S = T + P₁ᵀ O` (`v × o` entries, row by row). -/
def sMat (e : Expanded) (tMat : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, o, m) := (s.v, s.m, s.m)
  let mut acc := tMat
  for i in [0:v] do
    for j in [0:o] do
      for k in [0:i + 1] do
        acc := axpy t acc ((i * o + j) * m) e.o[j * v + k]! e.p1 (triIndex v k i * m) m
  return acc

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- Key generation from the secret seed: the public and secret keys in the parameter set's
format. -/
def keygenFromSeed (skSeed : ByteArray) : ByteArray × ByteArray :=
  let s := p.shape
  let e := s.expand skSeed
  let tMat := s.p1OPlusP2 e
  let p3 := s.field.pack (s.p3 e tMat)
  let pk := match p.format with
    | .classic => e.p1Bytes ++ e.p2Bytes ++ p3
    | _ => e.pkSeed ++ p3
  let sk := match p.format with
    | .pkcSkc => skSeed
    | _ => skSeed ++ e.oBytes ++ e.p1Bytes ++ s.field.pack (s.sMat e tMat)
  (pk, sk)

end ParamSet

end UOV
