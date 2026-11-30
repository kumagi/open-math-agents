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
for module in LogCertificate Bounded; do
  printf 'Checking %s\n' "$module"
  lean --root="$sources" -o "$build/$module.olean" "$sources/$module.lean"
done
if [[ -f "$build/Grid.lean" ]]; then
  printf 'Checking FastLog\n'
  lean --root="$sources" -o "$build/FastLog.olean" "$sources/FastLog.lean"
  printf 'Checking Grid\n'
  lean --root="$build" -o "$build/Grid.olean" "$build/Grid.lean"
fi
check_block() {
  local source=$1
  printf 'Checking %s\n' "${source##*/}"
  lean --root="$build" -o "${source%.lean}.olean" "$source"
}
if [[ -f "$build/Grid.lean" ]]; then
  export build
  export -f check_block
  printf '%s\0' "$build"/BoundsBlock*.lean |
    xargs -0 -n 1 -P "${TWO_BASES_JOBS:-2}" bash -c 'check_block "$1"' check-block
else
  for source in "$build"/BoundsBlock*.lean; do
    check_block "$source"
  done
fi
check_block "$build/Result.lean"
CHECK
