# AGENTS.md — assay-uov project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

assay-uov is a Lean 4 model of the UOV signature scheme on the Assay framework
(github.com/swva-technologies/assay) and VCVio: an executable model that reproduces the
reference's known-answer tests byte for byte, and proofs about the construction. The target
(NIST's round-3 package, the official KATs, the specification) is in `docs/PLAN.md`.

The Lean library and namespace are `UOV`. Never declare anything in a top-level
`Torsor` namespace (Mathlib has `class Torsor`); Assay's namespace is `Assay`.

For state, see `docs/PLAN.md` (milestones and the scheme contract), `docs/API_SURFACE.md`
(headline declarations and status) and `docs/DEVELOPMENT.md` (design and specification
quirks).

## Build and run

```bash
./scripts/setup_lean_env.sh
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build
lake build UOV.Parameters   # one module
.lake/packages/assay/gates/axiom_audit.sh UOV
lake env lean scripts/HeadlineStatements.lean
./scripts/fetch_kat.sh
lake exe kat
./scripts/build_reference.sh   # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it (DIFF_CASES, DIFF_FILES, ...)
```

**Dependencies.** `lakefile.lean` requires Assay at a pinned commit; Mathlib and VCVio come
through it. To move them, bump Assay first, then this pin, keep `lean-toolchain` equal to
Assay's, and pin the workflow in `.github/workflows/lean4-build.yml` to the same commit.

Before committing any `.lean` file, build that module with `lake build <Module.Path>`.

## Source layout

```
UOV.lean                 Root import file
UOV/
  Parameters.lean        The twelve round-3 parameter sets; sizes proved equal to the specification's table
  Field.lean             GF(16) and GF(256) (Assay's field4, field8): product tables, nibble packing, axpy
  KeyGen.lean            Key generation (executable): SHAKE256 and AES-128-CTR expansion, P3, S, the three key formats
  Sign.lean              Signing (executable): the vinegar loop, Gauss–Jordan elimination over the field
  Verify.lean            Verification (executable): the public map from P1, P2, P3 against SHAKE256(M ‖ salt)
  FieldModel.lean        Bytes as field elements (Field.val); table products are field products
  Folds.lean             Loops that add a term per step add their sum
  Model.lean             The stored matrices; evalP1, linearSystem, publicMap compute the forms
  KeyGenModel.lean       Key generation's S and P3 are Assay's signMatrix and publicP3
  Packing.lean           Reduced bytes, val injective; nibble packing round trips
  Correctness.lean       Honest signatures verify (ParamSet.verify_sign), every set and key format
  Security.lean          EUF-NMA in the random-oracle model ≤ (q + 1) · inverting the public map at a uniform digest
  Unforgeable.lean       EUF-CMA in the random-oracle model under the named simulator assumption SimulatesSigner
  SaltEncoding.lean      Field vectors as packed byte strings, a bijection; the fields as sampleable types
  SaltSign.lean          Salted UOV (App. A): EUF-CMA in the random-oracle model, no simulator assumption
  KatScheme.lean         The parameter sets as Assay signature schemes, for the known-answer and differential tests
  SigningSwap.lean       Round-3 EUF-CMA with no simulator assumption: inversion + a named signing distinguisher's advantage
scripts/
  setup_lean_env.sh      Lean environment setup
  HeadlineStatements.lean Headline statement freeze
  KnownAnswerTests.lean  Known-answer tests (`lake exe kat`) on Assay's runner
  Differential.lean      Differential tests against the reference (`lake exe diff`) on Assay's runner
  fetch_kat.sh           Regenerates the official KATs from NIST's package (C compiler, libcrypto), SHA-256 checked
  build_reference.sh     Unpacks the reference from the same package, builds its drivers under ASan and UBSan
docs/
  PLAN.md                Target and milestones
  API_SURFACE.md         Headline declarations and status
  DEVELOPMENT.md         Design and specification quirks
```

## Conventions

- `autoImplicit := false`; import only the Mathlib modules needed, never `import Mathlib`.
- Every file under `UOV/` starts with `module`, imports its API with `public import`,
  and opens `@[expose] public section`. `scripts/*.lean` are not modules.
- One commit per completed work unit; every commit builds.
- No `axiom`, no `sorry`. Cryptographic assumptions are `Prop`-valued hypotheses.
- Generic results go upstream: a lemma that does not mention UOV belongs in Assay, a
  generic primitive (a block cipher, a hash, a generator) in VCVio's `VCVio/Algorithms/`.
- Names describe content, never provenance: no workstream, phase, audit, step, session or
  temporary markers in identifiers (Assay's `gates/check_naming.sh` in CI).
- Executable code on byte arrays; each executable function is proved equal to a
  mathematical specification or listed as tested only in `docs/API_SURFACE.md`.

## Absolute policies

- **Security-by-docstring prohibition.** An identifier named after a security property must
  prove it or carry it as an explicit hypothesis.
- **Release messaging.** Every external claim states the result's status from
  `docs/API_SURFACE.md`: Proved, Proved under assumption (name the assumption), Statement
  only (never cited), Tested.
- **Pull requests.** No agent-session URLs in PR bodies or review comments.
- **Findings about the reference.** A crash, an out-of-bounds access or a divergence from the
  specification is reported to the maintainer before anything else, and stays out of public
  repositories until its disclosure.

## Pre-merge checks

CI calls Assay's reusable workflow `assay-gates.yml` with roots `UOV`: the build
without warnings, no `sorry`, no `axiom` declarations, manifest drift, hypothesis
consumption, the axiom audit, the headline statement freeze, the naming rule on new
declarations, the known-answer tests (`lake exe kat`) and the differential tests against the
reference built under the sanitizers (`lake exe diff`).
