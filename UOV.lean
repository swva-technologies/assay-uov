/-
  assay-uov - UOV signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import UOV.Parameters
public import UOV.Field
public import UOV.FieldModel
public import UOV.KeyGen
public import UOV.Sign
public import UOV.Verify
public import UOV.Folds
public import UOV.Model
public import UOV.KeyGenModel
public import UOV.Packing
public import UOV.Correctness
public import UOV.Security
public import UOV.Unforgeable
public import UOV.SaltEncoding
public import UOV.SaltSign
public import UOV.KatScheme
public import UOV.SigningSwap

/-!
# UOV

Root import file of the UOV model: executable key generation, signing and verification
checked against the reference's known-answer tests, with theorems on the same definitions.
-/
