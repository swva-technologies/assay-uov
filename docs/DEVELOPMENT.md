# Design

How the model is organised, which parts are executable and which are specifications, and
each place where the specification document, the reference code and the model disagree.

## Representation

The executable model works on byte arrays, one field element per byte (`Field.unpack`); the
reference's strings pack `GF(16)` elements two to a byte, element `2i` in the low nibble of
byte `i`, and `Field.pack` restores them. Products are read from a 65,536-entry table built
once per field from Assay's binary-field arithmetic (`Field.mulTable`), so the model shares its
field with the theorems in `Assay.BinaryField`.

The reference stores a system of `m` quadratic forms entry by entry: each matrix entry is the
vector of its `m` coordinates (`m` elements). `P₁` keeps the upper triangle row by row
(`triIndex`), `P₂` and `S` are `v × o` row by row, `O` is `o` columns of `v` elements, and
`P₃` is the `o × o` upper triangle. Key generation (`UOV/KeyGen.lean`) follows the
reference's `generate_keypair*`: `SHAKE256(sk_seed)` gives `pk_seed ‖ O`, AES-128 in counter
mode under `pk_seed` (block `i` encrypts twelve zero bytes and `i` as a big-endian 32-bit word)
gives `P₁ ‖ P₂` as one stream, then `P₃ = upper(Oᵀ (P₁ O + P₂))` and
`S = P₁ O + P₂ + P₁ᵀ O`.

Signing (`UOV/Sign.lean`) follows `ov_sign`. The salt is drawn once; the target is
`y = SHAKE256(M ‖ salt)`. Attempt `ctr = 0, …, 255` draws the vinegar vector
`SHAKE256(M ‖ salt ‖ sk_seed ‖ ctr)` and solves the `o × o` system `(x_vᵀ Sₖ) x = yₖ -
x_vᵀ P₁ₖ x_v`; the first nonsingular attempt gives `(x_v + O x, x) ‖ salt`. Only the vinegar is
redrawn, never the salt: this is why the published EUF-CMA proofs (which redraw the salt) do
not cover the scheme as specified (`docs/PLAN.md`, U4 and U6). A nonsingular system has one
solution, so the model's Gauss–Jordan elimination (`solve`) need not copy the reference's
constant-time elimination; it only has to detect singularity, which the known-answer tests
exercise but no theorem yet states. Verification (`UOV/Verify.lean`) evaluates
`[[P₁, P₂], [0, P₃]]` at the signature (`ov_publicmap`), expanding a compressed public key's
`P₁ ‖ P₂` from its seed, and compares bytes with `SHAKE256(M ‖ salt)`.

## Specification quirks

None found so far: the model follows the reference, and the known-answer tests it reproduces
are the official ones.

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
