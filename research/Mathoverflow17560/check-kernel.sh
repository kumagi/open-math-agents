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
result="$build/Result.lean"
block_sources=("$build"/BoundsBlock*.lean)
if [[ -f "$build/MixedResult.lean" ]]; then
  result="$build/MixedResult.lean"
  printf 'Checking SoundRange\n'
  lean --root="$sources" -o "$build/SoundRange.olean" "$sources/SoundRange.lean"
  check_block "$build/HighLogCertificate.lean"
  check_block "$build/HighBounded.lean"
  block_sources=()
  while IFS= read -r module; do
    block_sources+=("$build/$module.lean")
  done < <(sed -nE 's/^import ((BoundsBlock|HighBlock)[0-9]+)$/\1/p' "$result")
fi
if [[ -f "$build/Grid.lean" ]]; then
  export build
  export -f check_block
  printf '%s\0' "${block_sources[@]}" |
    xargs -0 -n 1 -P "${TWO_BASES_JOBS:-2}" bash -c 'check_block "$1"' check-block
else
  for source in "${block_sources[@]}"; do
    check_block "$source"
  done
fi
check_block "$result"
CHECK
