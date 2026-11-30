#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  printf 'usage: %s FORMAL_CONJECTURES BUILD_DIRECTORY\n' "$0" >&2
  exit 2
fi
fc=$(cd "$1" && pwd)
build=$(cd "$2" && pwd)
cd "$fc"
export LEAN_PATH="$build"
for name in CloseLogCertificate CloseBounded CloseCases CloseNonpowers; do
  lake env lean --root="$build" -o "$build/$name.olean" "$build/$name.lean"
done
