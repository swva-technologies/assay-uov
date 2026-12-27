/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

/-!
# Parameter sets

The twelve parameter sets of UOV round 3: four shapes `(q, n, m)` (`uov-Is` over `GF(16)`,
`uov-Ip`, `uov-III` and `uov-V` over `GF(256)`), each in three key formats. The *classic*
format stores the expanded public and secret keys; *pkc* compresses the public key to a seed
and `P₃`; *pkc_skc* also compresses the secret key to its 32-byte seed. Signatures are the
same in all three.

The byte sizes are computed from the shape as the reference's `params.h` computes them and
proved equal to the specification's table (`sizes_eq_table`).
-/

@[expose] public section

namespace UOV

/-- The base field: `GF(16)` (elements packed two to a byte) or `GF(256)`. -/
inductive Field where
  | gf16
  | gf256
  deriving DecidableEq, Repr

/-- The key format. -/
inductive KeyFormat where
  /-- Expanded public and secret keys. -/
  | classic
  /-- Compressed public key (seed and `P₃`), expanded secret key. -/
  | pkc
  /-- Compressed public and secret keys. -/
  | pkcSkc
  deriving DecidableEq, Repr

/-- The shape of a parameter set: the field, `n` variables and `m` equations. -/
structure Shape where
  /-- The shape's name in the specification: `Is`, `Ip`, `III` or `V`. -/
  name : String
  /-- The base field. -/
  field : Field
  /-- The number of variables. -/
  n : Nat
  /-- The number of equations, which is also the number of oil variables. -/
  m : Nat
  deriving DecidableEq, Repr

/-- The four shapes of round 3. -/
def shapeIs : Shape := ⟨"Is", .gf16, 160, 64⟩
/-- `uov-Ip`. -/
def shapeIp : Shape := ⟨"Ip", .gf256, 119, 45⟩
/-- `uov-III`. -/
def shapeIII : Shape := ⟨"III", .gf256, 193, 72⟩
/-- `uov-V`. -/
def shapeV : Shape := ⟨"V", .gf256, 259, 96⟩

/-- The number of entries of an upper-triangular `k × k` matrix. -/
def triangle (k : Nat) : Nat := k * (k + 1) / 2

/-- The public-key seed length. -/
def pkSeedBytes : Nat := 16
/-- The secret-key seed length. -/
def skSeedBytes : Nat := 32
/-- The salt length. -/
def saltBytes : Nat := 16

namespace Shape

variable (s : Shape)

/-- The number of vinegar variables, `v = n - m`. -/
def v : Nat := s.n - s.m

/-- The bytes of a vector of `k` field elements (two per byte over `GF(16)`). -/
def vecBytes (k : Nat) : Nat := match s.field with
  | .gf16 => k / 2
  | .gf256 => k

/-- Bytes of `P₁`: `m` upper-triangular `v × v` matrices, stored entry-major. -/
def p1Bytes : Nat := s.vecBytes s.m * triangle s.v
/-- Bytes of `P₂` (and of `S`): `m` matrices `v × m`. -/
def p2Bytes : Nat := s.vecBytes s.m * (s.v * s.m)
/-- Bytes of `P₃`: `m` upper-triangular `m × m` matrices. -/
def p3Bytes : Nat := s.vecBytes s.m * triangle s.m
/-- Bytes of the secret matrix `O` (`m` columns of `v` entries). -/
def oBytes : Nat := s.m * s.vecBytes s.v

/-- The expanded public key: `m` upper-triangular `n × n` matrices. -/
def expandedPublicKeyBytes : Nat := s.vecBytes s.m * triangle s.n
/-- The compressed public key: the seed and `P₃`. -/
def compressedPublicKeyBytes : Nat := pkSeedBytes + s.p3Bytes
/-- The expanded secret key: the seed, `O`, `P₁` and `S`. -/
def expandedSecretKeyBytes : Nat := skSeedBytes + s.oBytes + s.p1Bytes + s.p2Bytes
/-- The signature: `n` field elements and the salt. -/
def signatureBytes : Nat := s.vecBytes s.n + saltBytes

end Shape

/-- One parameter set: a shape and a key format. -/
structure ParamSet where
  /-- The shape. -/
  shape : Shape
  /-- The key format. -/
  format : KeyFormat
  deriving DecidableEq, Repr

namespace ParamSet

variable (p : ParamSet)

/-- The parameter set's name, as the directory of its KAT file: `Ip`, `Ip-pkc`, `Ip-pkc-skc`. -/
def name : String := match p.format with
  | .classic => p.shape.name
  | .pkc => p.shape.name ++ "-pkc"
  | .pkcSkc => p.shape.name ++ "-pkc-skc"

/-- Public-key length in bytes. -/
def publicKeyBytes : Nat := match p.format with
  | .classic => p.shape.expandedPublicKeyBytes
  | _ => p.shape.compressedPublicKeyBytes

/-- Secret-key length in bytes. -/
def secretKeyBytes : Nat := match p.format with
  | .pkcSkc => skSeedBytes
  | _ => p.shape.expandedSecretKeyBytes

/-- Signature length in bytes. -/
def signatureBytes : Nat := p.shape.signatureBytes

end ParamSet

/-- Every parameter set of the specification, in the reference's order. -/
def allParamSets : List ParamSet :=
  [shapeIs, shapeIp, shapeIII, shapeV].flatMap fun s =>
    [⟨s, .classic⟩, ⟨s, .pkc⟩, ⟨s, .pkcSkc⟩]

/-- The sizes of the specification's parameter table (the README of the round-3 package):
name, expanded public key, expanded secret key, compressed public key, signature. -/
def sizeTable : List (String × Nat × Nat × Nat × Nat) :=
  [("Ip", 321300, 278087, 46591, 135), ("Is", 412160, 348704, 66576, 96),
   ("III", 1347912, 1167440, 189232, 209), ("V", 3232320, 2801024, 446992, 275)]

/-- The sizes computed from the shapes are the specification's table. -/
theorem sizes_eq_table :
    [shapeIp, shapeIs, shapeIII, shapeV].map (fun s => (s.name, s.expandedPublicKeyBytes,
      s.expandedSecretKeyBytes, s.compressedPublicKeyBytes, s.signatureBytes)) = sizeTable := by
  decide +kernel

end UOV
