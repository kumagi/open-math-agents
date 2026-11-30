#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  printf 'usage: %s FORMAL_CONJECTURES RESEARCH_DIRECTORY BUILD_DIRECTORY\n' "$0" >&2
  exit 2
fi
formal=$(cd "$1" && pwd)
sources=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
cd "$formal"
export LEAN_PATH="$build"
lake env bash -s -- "$sources" "$build" <<'CHECK'
set -euo pipefail
sources=$1
build=$2
for source in AffineRuns Pratt Replay; do
  printf 'Checking %s\n' "$source"
  lean --root="$sources" -o "$build/$source.olean" "$sources/$source.lean"
done
for source in "$build"/PrimeBlock*.lean "$build"/ReplayBlock*.lean "$build"/KernelResult.lean; do
  printf 'Checking %s\n' "${source##*/}"
  lean --root="$build" -o "${source%.lean}.olean" "$source"
done
CHECK
