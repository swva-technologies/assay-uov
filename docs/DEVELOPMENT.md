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
exercise but no theorem states. Before it uses a solution, the model checks it: `x` must be
`o` reduced elements with `L x = r` (`Shape.solves`). For the reference's outputs the check
always passes (a solution of a nonsingular system solves it), so it changes no output, and it
makes correctness independent of `solve`. Verification (`UOV/Verify.lean`) evaluates
`[[P₁, P₂], [0, P₃]]` at the signature (`ov_publicmap`), expanding a compressed public key's
`P₁ ‖ P₂` from its seed, and compares bytes with `SHAKE256(M ‖ salt)`.

## Correctness proof

`ParamSet.verify_sign` (`UOV/Correctness.lean`) states that honest signatures verify. Each
loop over the byte arrays is a fold, and each fold computes a matrix expression over the field
`AdjoinRoot` of Assay's modulus (`Field.val`, `UOV/FieldModel.lean`): `UOV/Model.lean` reads the
stored `P₁`, `P₂`, `P₃`, `O` as matrices and proves that `evalP1`, `linearSystem` and
`publicMap` compute `x_vᵀ P₁ₖ x_v`, the rows `x_vᵀ Sₖ` and the public map;
`UOV/KeyGenModel.lean` proves that key generation's `S` and `P₃` are Assay's `signMatrix` and
`publicP3`. With the checked solution, `Assay.Multivariate.eval_signature_blocks_eq` gives the
public map's value at the signature, coordinate by coordinate. All values are reduced bytes
(below `2^4` for `GF(16)`), on which `Field.val` is injective (`UOV/Packing.lean`), so equal
values are equal bytes; packing and unpacking invert each other on them, which covers the three
key formats.

## Security without signing queries

`ParamSet.prEvent_nmaExperiment_le` (`UOV/Security.lean`) models the digest `SHAKE256(M ‖ salt)`
as a random oracle into byte strings of the digest's length (`Digest`); verification is the
public map's check against a digest (`verify_eq_verifyDigest`, by definition). A forger that
asks no signatures outputs a message and a signature; with its output read as the hash input
`M ‖ salt` and the signature, it has the shape of Assay's `withFinal`, so Assay's
`prEvent_romImpl_withFinal_eq` gives a solver (`embedSolver`) that inverts the public map of a
generated key at a uniform digest, losing the factor `q + 1` for `q` hash queries. The target
digests are uniform byte strings: for `GF(16)` every byte packs two elements, so every string is
a packed digest; for `GF(256)` every byte is an element. The bound is a reduction, not a
hardness claim: inversion of the public map is the problem it names.

## Security under chosen messages

`ParamSet.unforgeableAdvantage_le` (`UOV/Unforgeable.lean`) bounds the chosen-message advantage
of the scheme in the random-oracle model (`sigAlg`: a uniform salt, the digest of `M ‖ salt` from
the oracle, the reference's signing against it). The simulator `simSign` signs from the public
key: a uniform salt and signature vector `x`, and the digest of `M ‖ salt` programmed to the
public map at `x`. That the scheme's signer can be replaced by it is assumed, for the given
forger, as `SimulatesSigner` (round-3 UOV redraws the vinegar with the salt fixed, so the
published proofs for the salt-redrawing scheme do not apply; U6 aims to discharge it). Assay's
overlay reduction then gives a no-message forger, `overlayNmaForger`, whose digest queries are
the adversary's own: the simulator asks none. The overlay's bad event, the judge asking a
programmed input, is impossible: the judge asks only `M* ‖ salt*` with a 16-byte salt and accepts
only an unsigned `M*`, and every programmed input is a signed message followed by a 16-byte salt
(`OverlayInv`), so equal inputs would have equal messages. The scheme has a single hash
function; the second one of Assay's overlay is the empty specification `[]ₒ`.

## Salted UOV under chosen messages

`ParamSet.unforgeableAdvantage_saltSigAlg_le` (`UOV/SaltSign.lean`) bounds the salted signer of
the specification's Appendix A with no simulator assumption. `saltSign K` draws the vinegar
vector `x_v` once, then up to `K` uniform salts. For each, it solves `P(x_v + O y, y) = t` for the
digest `t` of `M ‖ salt` and, if solutions exist, returns a uniform one (Assay's `retrySign`
with `preimageAttempt`). In characteristic two the public map at `(x_v + O y, y)` is
`x_vᵀ P₁ₖ x_v + x_vᵀ Sₖ y` (`publicMap_sigVec`), affine in `y`, so its fibres have the size of
the kernel. Assay's `measureETVDist_retryCore_preimage_le` then puts the signer within
`saltFailure` of drawing a salt and a uniform `y`. Since `(x_v, y) ↦ (x_v + O y, y)` is a
bijection, that is a uniform signature vector with its digest programmed, which is `simSign`
(`retrySim_saltDraw`). Assay's `cmaExperiment_retrySign_le`, applied per key and averaged over
key generation, adds the salt-collision terms and `qS · saltFailureAvg K`. The overlay and
embedding steps are those of the round-3 bound. `saltFailureAvg K` is the expectation, over the
seed and the vinegar vector, of the share of digests outside the image to the power `K`. It is at
most `(1 - 1/|Digest|)^K` for every key (`saltFailureAvg_le`). A tighter numeric bound would need
`P₁`, `P₂` uniform, which the AES-expanded keys are not provably.

## The round-3 signer without a simulator assumption

Round-3 UOV keeps one fresh salt and retries the vinegar vector, derived from the secret seed,
until the oil system is invertible. Its signature vectors therefore avoid the vinegar vectors
whose system is singular, about `1/q` of them, so they are not statistically close to the
uniform vectors of `simSign`, and no statistical argument removes `SimulatesSigner`.
`ParamSet.simulatesSigner_signingAdvantage` (`UOV/SigningSwap.lean`) replaces it by a
computational quantity. Signing is Assay's salt-retrying signer with one attempt
(`signQ_eq_oneSaltSign`); its digest is fresh unless the salt was hashed before
(`measureETVDist_retrySign_le`, the `(qS · qH + C(qS, 2)) / |salts|` term). The fresh signer
draws from `honestDraw`: a fresh salt, a uniform digest and the signature on them. Assay's keyed
challenge game (`signerGame_le_keyedChalAdvantage`) swaps it for `simDraw`, a fresh salt and a
uniform signature vector with its image, whose signer is `simSign`'s programming signer. The
cost is the advantage of `signingDistinguisher`, which runs the forger's game from the public key
and asks the challenge oracle at each signing query. That this advantage is small is the
many-sample assumption: given the public key, `qS` honest signatures on uniform digests look like
`qS` uniform vectors with their images. One sample would not suffice, since a hybrid over the
signatures would have to make the others, which needs the secret key. The assumption is not
proved; the bound names the distinguisher, and `unforgeableAdvantage_le_signingAdvantage` is the
chosen-message bound with it.

## Differential tests

`lake exe diff` (`scripts/Differential.lean`) runs each parameter set of `UOV.KatScheme` beside
the round-3 reference on Assay's differential runner. `scripts/build_reference.sh` unpacks the
reference from the NIST package that `fetch_kat.sh` uses and compiles, per set, Assay's NIST-API
driver with the set's sources and the package's NIST generator (`_NIST_KAT_`), under
AddressSanitizer and UBSan. On fresh random seeds and messages, keys and signed messages must be
byte-equal, and verification must agree on the honest signature and on modified ones. The
reference's `PROJ` directories `Is_pkc` and so on are the model's `Is-pkc`.

Ten cases of every set (seed 7) agree, with no sanitizer report. Both sides sometimes accept a
signature under a public key with one bit flipped. That is expected: a flipped bit of a
coefficient of `P_k` at `(i, j)` changes `P(s)` only by that bit times `s_i s_j`, which is zero
when a coordinate of `s` is zero.

## Specification quirks

None found so far: the model follows the reference, and the known-answer tests it reproduces
are the official ones.

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
