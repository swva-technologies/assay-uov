/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Sign

/-!
# Verification

The reference's verification (`ov_verify`, `ov_expand_and_verify`), executable on byte arrays:
evaluate the public system `[[P₁, P₂], [0, P₃]]` at the signature's `n` elements
(`ov_publicmap`) and compare, as bytes, with `SHAKE256(M ‖ salt)`. A compressed public key is
expanded first: `P₁` and `P₂` from its seed by AES-128-CTR.
-/

@[expose] public section

namespace UOV

open Assay.Kat.Bytes

namespace Shape

variable (s : Shape)

/-- The public system at `x` (`n` elements, unpacked), from `P₁`, `P₂`, `P₃` (unpacked, entry
by entry): `Σ_{i ≤ j} xᵢ xⱼ Pᵢⱼ` over the three blocks. -/
def publicMap (p1 p2 p3 x : ByteArray) : ByteArray := Id.run do
  let t := s.field.mulTable
  let (v, o, m) := (s.v, s.m, s.m)
  let mut acc := ByteArray.mk (Array.replicate m 0)
  for i in [0:v] do
    for k in [i:v] do
      acc := axpy t acc 0 (gmul t x[i]! x[k]!) p1 (triIndex v i k * m) m
  for i in [0:v] do
    for j in [0:o] do
      acc := axpy t acc 0 (gmul t x[i]! x[v + j]!) p2 ((i * o + j) * m) m
  for a in [0:o] do
    for b in [a:o] do
      acc := axpy t acc 0 (gmul t x[v + a]! x[v + b]!) p3 (triIndex o a b * m) m
  return acc

/-- Verify a detached signature against the public key's blocks (packed bytes). -/
def verifyWith (p1Bytes p2Bytes p3Bytes msg sig : ByteArray) : Bool :=
  let n := s.vecBytes s.n
  if sig.size != n + saltBytes then false else
  let x := s.field.unpack (sig.extract 0 n)
  let salt := sig.extract n (n + saltBytes)
  let y := s.publicMap (s.field.unpack p1Bytes) (s.field.unpack p2Bytes)
    (s.field.unpack p3Bytes) x
  s.field.pack y == s.digest msg salt

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- Verify a detached signature under the public key `pk` (in the parameter set's format). -/
def verify (pk msg sig : ByteArray) : Bool :=
  let s := p.shape
  if pk.size != p.publicKeyBytes then false else
  match p.format with
  | .classic =>
    s.verifyWith (pk.extract 0 s.p1Bytes) (pk.extract s.p1Bytes (s.p1Bytes + s.p2Bytes))
      (pk.extract (s.p1Bytes + s.p2Bytes) pk.size) msg sig
  | _ =>
    let stream := aesCtr (pk.extract 0 pkSeedBytes) (s.p1Bytes + s.p2Bytes)
    s.verifyWith (stream.extract 0 s.p1Bytes) (stream.extract s.p1Bytes (s.p1Bytes + s.p2Bytes))
      (pk.extract pkSeedBytes pk.size) msg sig

end ParamSet

end UOV
