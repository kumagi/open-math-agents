#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  printf 'usage: %s FORMAL_CONJECTURES RESEARCH_DIRECTORY BUILD_DIRECTORY\n' "$0" >&2
  exit 2
fi
fc=$(cd "$1" && pwd)
sources=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
cd "$fc"
export LEAN_PATH="$build"
lake env bash -s -- "$sources" "$build" <<'CHECK'
set -euo pipefail
sources=$1
build=$2
for name in TwinSums BoundedWitnesses; do
  printf 'Checking %s\n' "$name"
  lean --root="$sources" -o "$build/$name.olean" "$sources/$name.lean"
done
check_module() {
  local file=$1
  printf 'Checking %s\n' "${file##*/}"
  lean --root="$build" -o "${file%.lean}.olean" "$file"
}
export build
export -f check_module
check_module "$build/TwinMask.lean"
printf '%s\0' "$build"/TablePart*.lean |
  xargs -0 -n 1 -P "${TWIN_SUM_JOBS:-4}" bash -c 'check_module "$1"' check-module
check_module "$build/TwinTable.lean"
printf '%s\0' "$build"/WitnessPart*.lean |
  xargs -0 -n 1 -P "${TWIN_SUM_JOBS:-4}" bash -c 'check_module "$1"' check-module
check_module "$build/Result.lean"
CHECK
