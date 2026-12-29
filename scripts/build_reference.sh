#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Unpack the UOV round-3 reference implementation from NIST's submission package (the one
# scripts/fetch_kat.sh regenerates the known-answer tests from, pinned by its SHA-256) into
# .lake/reference/src, and build, per parameter set, Assay's driver of the NIST signature API
# (differential/nist_sign_driver.c of the pinned Assay) with the reference's sources and its
# NIST generator (nistkat/rng.c, with _NIST_KAT_ as for its known-answer tests), under
# AddressSanitizer and UBSan, as .lake/reference/<set>. `lake exe diff` runs them. Needs
# OpenSSL's libcrypto (for the NIST generator).
#
# Usage (from the repository root): scripts/build_reference.sh
set -euo pipefail

PACKAGE_URL="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV-R3.zip"
PACKAGE_SHA256="13a1c0e9b3c17022c79e611f27e1210471d7ee0a65b4df6cccb872e8b115c7b9"
REF_SUBDIR="UOV-R3/Reference_Implementation"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/.lake/reference"
SRC="$OUT/src"
DRIVER="$ROOT/.lake/packages/assay/differential/nist_sign_driver.c"
CC="${CC:-cc}"
FLAGS=(-O1 -g -std=gnu11 -fsanitize=address,undefined -fno-sanitize-recover=all
  -fno-omit-frame-pointer -D_NIST_KAT_)

[ -f "$DRIVER" ] || { echo "missing $DRIVER: run lake build first" >&2; exit 1; }

stamp="$SRC/.package-sha256"
if ! { [ -f "$stamp" ] && [ "$(cat "$stamp")" = "$PACKAGE_SHA256" ]; }; then
  work="$(mktemp -d)"
  trap 'rm -rf "$work"' EXIT
  curl -fsSL --retry 3 -o "$work/package.zip" "$PACKAGE_URL"
  echo "$PACKAGE_SHA256  $work/package.zip" | sha256sum -c --quiet -
  unzip -q "$work/package.zip" "$REF_SUBDIR/*" -d "$work/unpacked"
  rm -rf "$SRC"
  mkdir -p "$SRC"
  cp -R "$work/unpacked/$REF_SUBDIR/." "$SRC/"
  echo "$PACKAGE_SHA256" > "$stamp"
fi

# The reference's directory of each parameter set, and the model's name for it.
for proj in Is Is_pkc Is_pkc_skc Ip Ip_pkc Ip_pkc_skc III III_pkc III_pkc_skc V V_pkc V_pkc_skc; do
  name="${proj//_/-}"
  "$CC" "${FLAGS[@]}" -I"$SRC/$proj" -I"$SRC/nistkat" -o "$OUT/$name" "$DRIVER" \
    "$SRC/$proj"/*.c "$SRC/nistkat/rng.c" -lcrypto
  echo "built $OUT/$name"
done
