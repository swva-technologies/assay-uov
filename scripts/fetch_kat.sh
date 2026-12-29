#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Known-answer tests of UOV round 3 into kat/reference/<set>/PQCsignKAT_<sk bytes>.rsp.
#
# The UOV team publishes its KATs (1.7 GB) on Google Drive, not in NIST's submission package.
# By default this script downloads NIST's package (5 MB, pinned by SHA-256), builds the
# package's reference KAT generator for each parameter set, regenerates the .rsp file and
# checks it against the SHA-256 of the official file (recorded below from the Drive archive,
# where every file equals the regenerated one). FETCH_OFFICIAL=1 downloads the Drive archive
# itself (pinned by SHA-256) instead. KAT_SETS=Is,Ip-pkc,... picks parameter sets.
#
# Regenerating needs a C compiler and OpenSSL's libcrypto (the generator's AES-256 DRBG).
set -euo pipefail

PACKAGE_URL="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV-R3.zip"
PACKAGE_SHA256="13a1c0e9b3c17022c79e611f27e1210471d7ee0a65b4df6cccb872e8b115c7b9"
OFFICIAL_ID="1mwf6Rj2TdQmLRLj04T6MkESF_D-GwyCt"
OFFICIAL_SHA256="8c876ecfc688ba920cb4688f634c98017436ce271b4be498996368bec0418410"

# Parameter set, the reference's PROJ name, the .rsp file, and its official SHA-256.
SETS="
Is Is PQCsignKAT_348704.rsp 009a5a002c1e385055e596cb1d2a5100718770378255a15fa08884f6cb84e00d
Is-pkc Is_pkc PQCsignKAT_348704.rsp 5a8219aaed55759825e86b78991fcb25d09985aaa9ffbb0001b2e6e0c9c5a944
Is-pkc-skc Is_pkc_skc PQCsignKAT_32.rsp 461679a78490f47c7b5b91024868828274946a798d55d52718166ab882155ed4
Ip Ip PQCsignKAT_278087.rsp 0ff65c2284215009dfecf873128d6dafa35d4b73d1873da27c9eb87a36a478dd
Ip-pkc Ip_pkc PQCsignKAT_278087.rsp cf1de4ef6b4ec3476b36889b355423fa1dc01f18853d239fea5925028153f592
Ip-pkc-skc Ip_pkc_skc PQCsignKAT_32.rsp 8249d5c417e8b7fc906102244f1339f0e8a95a875777e08272d8b648c6204a98
III III PQCsignKAT_1167440.rsp 908facfe4f24e549693cbb67507c14a07fab8f0f8cf5d654998a19d27567eecc
III-pkc III_pkc PQCsignKAT_1167440.rsp a03105ede4ed28ab5fea8d477768066022da2a5fc81341b1b300c791ef7ac288
III-pkc-skc III_pkc_skc PQCsignKAT_32.rsp 17db0e5c11722f22707cb1af77b8883007ff7f20beb309f4ebb294cffb3d4839
V V PQCsignKAT_2801024.rsp 5bb6ce23a48242e941ed39a28df90d600f5c7b8a00f4150eba04a778d6f2eda9
V-pkc V_pkc PQCsignKAT_2801024.rsp 7f15d71bafdf154dbd2fe2daacf1307179d905434a21f58009e5dc4deb17bdcd
V-pkc-skc V_pkc_skc PQCsignKAT_32.rsp 0c363914e0f78e50b55fec7bba373a6a37de40be3094a987ad31186d20a9beac
"

dest="kat/reference"
want="${KAT_SETS:-}"
selected() { [ -z "$want" ] || [[ ",$want," == *",$1,"* ]]; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$dest"

if [ "${FETCH_OFFICIAL:-0}" = 1 ]; then
  # Drive answers a large file with a virus-scan warning page that carries the download's uuid.
  base="https://drive.usercontent.google.com/download?id=$OFFICIAL_ID&export=download"
  uuid="$(curl -fsSL "$base" | grep -oE 'name="uuid" value="[^"]*"' | sed 's/.*value="//; s/"//')"
  curl -fsSL --retry 3 -o "$work/kat.zip" "$base&confirm=t&uuid=$uuid"
  echo "$OFFICIAL_SHA256  $work/kat.zip" | sha256sum -c --quiet -
fi

curl -fsSL --retry 3 -o "$work/package.zip" "$PACKAGE_URL"
echo "$PACKAGE_SHA256  $work/package.zip" | sha256sum -c --quiet -
unzip -q "$work/package.zip" 'UOV-R3/Reference_Implementation/*' -d "$work"
ref="$work/UOV-R3/Reference_Implementation"

count=0
while read -r name proj rsp sha; do
  [ -n "$name" ] || continue
  selected "$name" || continue
  out="$dest/$name/$rsp"
  if [ -f "$out" ] && echo "$sha  $out" | sha256sum -c --quiet - 2>/dev/null; then
    count=$((count + 1)); continue
  fi
  mkdir -p "$dest/$name"
  if [ "${FETCH_OFFICIAL:-0}" = 1 ]; then
    unzip -p "$work/kat.zip" "KAT/$name/$rsp" > "$out"
    unzip -p "$work/kat.zip" "KAT/$name/${rsp%.rsp}.req" > "$dest/$name/${rsp%.rsp}.req"
  else
    make -s -C "$ref" clean > /dev/null
    make -s -C "$ref" PROJ="$proj" KAT=1 > /dev/null
    (cd "$dest/$name" && "$ref/PQCgenKAT_sign" > /dev/null)
  fi
  echo "$sha  $out" | sha256sum -c --quiet -
  count=$((count + 1))
done <<< "$SETS"
echo "kat/reference holds $count official .rsp files (SHA-256 checked)"
