/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Verify
public import Assay.RandomOracle.Embed
public import Assay.RandomOracle.Sampling

/-!
# Unforgeability without signing queries

UOV is hash-and-sign: a signature `(x, salt)` verifies when the public map at `x` equals the
digest `SHAKE256(M ‖ salt)`. With the digest modelled as a random oracle into byte strings of
the digest's length, a forger that asks no signatures (EUF-NMA) and makes at most `q` hash
queries yields a solver that inverts the public map at a uniform digest, with the factor
`q + 1` (Assay's `prEvent_romImpl_withFinal_eq`).

## Main definitions

* `ParamSet.verifyDigest`: verification against a given digest; `verify` is it at the digest
  `SHAKE256(M ‖ salt)` (`verify_eq_verifyDigest`).
* `ParamSet.nmaExperiment`: the EUF-NMA experiment with the digest as a random oracle.
* `ParamSet.inversionExperiment`: inverting the public map of a generated key at a uniform
  digest, the problem the bound reduces to (no hardness is assumed).
* `ParamSet.embedSolver`: the solver built from a forger.

## Main results

* `ParamSet.prEvent_nmaExperiment_le`: EUF-NMA ≤ `(q + 1)` times the solver's inversion
  probability.
-/

@[expose] public section

open OracleComp OracleSpec Assay.RandomOracle VCVio.Algorithms

namespace UOV

namespace Shape

variable (s : Shape)

/-- Verify a detached signature against the public key's blocks (packed bytes) and a digest. -/
def verifyDigestWith (p1Bytes p2Bytes p3Bytes sig d : ByteArray) : Bool :=
  let n := s.vecBytes s.n
  if sig.size != n + saltBytes then false else
  let x := s.field.unpack (sig.extract 0 n)
  let y := s.publicMap (s.field.unpack p1Bytes) (s.field.unpack p2Bytes)
    (s.field.unpack p3Bytes) x
  s.field.pack y == d

/-- The hash input of a signature: the message, then the signature's salt. -/
def hashInput (msg sig : ByteArray) : ByteArray :=
  msg ++ sig.extract (s.vecBytes s.n) (s.vecBytes s.n + saltBytes)

/-- Verification is verification against the digest `SHAKE256(M ‖ salt)`. -/
theorem verifyWith_eq (p1Bytes p2Bytes p3Bytes msg sig : ByteArray) :
    s.verifyWith p1Bytes p2Bytes p3Bytes msg sig =
      s.verifyDigestWith p1Bytes p2Bytes p3Bytes sig
        (Keccak.shake256 (s.hashInput msg sig) (s.vecBytes s.m)) :=
  rfl

end Shape

namespace ParamSet

variable (p : ParamSet)

/-- Verify a detached signature under the public key `pk` against a digest `d`. -/
def verifyDigest (pk sig d : ByteArray) : Bool :=
  let s := p.shape
  if pk.size != p.publicKeyBytes then false else
  match p.format with
  | .classic =>
    s.verifyDigestWith (pk.extract 0 s.p1Bytes) (pk.extract s.p1Bytes (s.p1Bytes + s.p2Bytes))
      (pk.extract (s.p1Bytes + s.p2Bytes) pk.size) sig d
  | _ =>
    let stream := aesCtr (pk.extract 0 pkSeedBytes) (s.p1Bytes + s.p2Bytes)
    s.verifyDigestWith (stream.extract 0 s.p1Bytes)
      (stream.extract s.p1Bytes (s.p1Bytes + s.p2Bytes)) (pk.extract pkSeedBytes pk.size) sig d

/-- Verification is verification against the digest `SHAKE256(M ‖ salt)`. -/
theorem verify_eq_verifyDigest (pk msg sig : ByteArray) :
    p.verify pk msg sig = p.verifyDigest pk sig
      (Keccak.shake256 (p.shape.hashInput msg sig) (p.shape.vecBytes p.shape.m)) := by
  unfold verify verifyDigest
  split <;> rfl

/-- Digests: byte strings of the digest's length. -/
abbrev Digest : Type := {b : ByteArray // b.size = p.shape.vecBytes p.shape.m}

/-- The oracles of a forger: uniform sampling and the digest as a random oracle. -/
abbrev oracles : OracleSpec (ℕ ⊕ ByteArray) := unifSpec + (ByteArray →ₒ p.Digest)

/-- The public key of a uniform secret seed. -/
noncomputable def publicKey : ProbComp ByteArray := do
  let seed ← $ᵗ {b : ByteArray // b.size = skSeedBytes}
  pure (p.keygenFromSeed seed.val).1

/-- **The EUF-NMA experiment in the random-oracle model.** The forger gets a public key and
outputs a message and a signature; the verifier hashes the message and the signature's salt with
the random oracle and checks the signature against that digest. -/
noncomputable def nmaExperiment
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) : ProbComp Bool := do
  let pk ← p.publicKey
  (simulateQ (ByteArray →ₒ p.Digest).romImpl (do
    let z ← A pk
    let d ← (liftM (p.oracles.query (.inr (p.shape.hashInput z.1 z.2))) :
      OracleComp p.oracles p.Digest)
    pure (p.verifyDigest pk z.2 d.val))).run' ∅

/-- **Inverting the public map at a uniform digest**: the solver gets a generated public key and
a uniform digest, and wins when its output verifies against that digest. -/
noncomputable def inversionExperiment (solver : ByteArray → p.Digest → ProbComp ByteArray) :
    ProbComp Bool := do
  let pk ← p.publicKey
  let y ← $ᵗ p.Digest
  let sig ← solver pk y
  pure (p.verifyDigest pk sig y.val)

/-- The forger with its output replaced by the hash input and the signature. -/
def pointForger (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) (pk : ByteArray) :
    OracleComp p.oracles (ByteArray × ByteArray) :=
  (fun z => (p.shape.hashInput z.1 z.2, z.2)) <$> A pk

/-- **The inversion solver built from a forger**: embed the target digest at a guessed fresh
hash query of the forger, and output its signature. -/
noncomputable def embedSolver (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) (pk : ByteArray)
    (y : p.Digest) : ProbComp ByteArray :=
  Prod.fst <$> embedReduction q (p.pointForger A pk) y

/-- **EUF-NMA of UOV in the random-oracle model.** A forger that asks no signatures and makes at
most `q` hash queries forges with probability at most `q + 1` times the probability that
`embedSolver q A` inverts the public map of a generated key at a uniform digest. -/
theorem prEvent_nmaExperiment_le (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray))
    (hA : ∀ pk, (A pk).IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let b ← p.nmaExperiment A}[b = true] ≤
      (q + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver q A)}[b = true] := by
  -- For each public key, the forger with its hash input as output is Assay's `withFinal`
  -- shape; the embedding theorem gives the factor `q + 1`, and dropping the guess's success
  -- leaves the solver's win. The public key is then averaged over.
  have hkey : ∀ pk, Pr{let b ← (simulateQ (ByteArray →ₒ p.Digest).romImpl (do
        let z ← A pk
        let d ← (liftM (p.oracles.query (.inr (p.shape.hashInput z.1 z.2))) :
          OracleComp p.oracles p.Digest)
        pure (p.verifyDigest pk z.2 d.val))).run' ∅}[b = true] ≤
      (q + 1) * Pr{let b ← (do
        let y ← ($ᵗ p.Digest : ProbComp p.Digest)
        let sig ← p.embedSolver q A pk y
        pure (p.verifyDigest pk sig y.val))}[b = true] := by
    intro pk
    have hcomp : (do
        let z ← A pk
        let d ← (liftM (p.oracles.query (.inr (p.shape.hashInput z.1 z.2))) :
          OracleComp p.oracles p.Digest)
        pure (p.verifyDigest pk z.2 d.val)) =
        (fun z => p.verifyDigest pk z.2.1 z.2.2.val) <$> withFinal (p.pointForger A pk) := by
      simp [withFinal, pointForger, map_bind, bind_map_left]
    rw [hcomp, simulateQ_map, StateT.run'_map']
    simp only [Functor.map_map]
    refine (prEvent_romImpl_withFinal_eq q (p.pointForger A pk) ?_
      (fun sig y => p.verifyDigest pk sig y.val = true)).le.trans ?_
    · unfold pointForger
      rw [map_eq_bind_pure_comp]
      exact isQueryBoundP_bind_le (n := q) (m := 0) (hA pk) (fun _ _ => by simp) (by omega)
    gcongr
    refine (prEvent_mono_of_support _ _ _ fun r _ h => h.2).trans_eq ?_
    simp [embedGame, embedSolver, map_bind]
  unfold nmaExperiment inversionExperiment
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun pk => ?_
  rw [mul_left_comm]
  gcongr
  exact hkey pk

end ParamSet

end UOV
