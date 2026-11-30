#!/usr/bin/env bash
set -euo pipefail

if (( $# < 3 || $# > 4 )); then
  printf '%s\n' 'Usage: replay.sh OPEN_MATH_REPOSITORY FORMAL_CONJECTURES BUILD_DIRECTORY [JOBS]' >&2
  exit 2
fi

source_dir=$(cd "$(dirname "$0")" && pwd)
repository=$(cd "$1" && pwd)
fc=$(cd "$2" && pwd)
mkdir -p "$3"
build=$(cd "$3" && pwd)
jobs=1
if (( $# == 4 )); then jobs=$4; fi
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
  printf '%s\n' 'JOBS must be a positive integer' >&2
  exit 2
fi

python3 "$source_dir/prepare-bb4.py" "$repository" "$build"
cd "$fc"
lake build FormalConjectures.Wikipedia.BusyBeaver
export BB4_BUILD="$build" BB4_LANES="$jobs"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$BB4_BUILD:$LEAN_PATH"
  for module in R_BusyBeaver_BB_4_R2 R_BusyBeaver_BB_4_R2_H1_R1 R_BusyBeaver_BB_4_R2_H2_R1; do
    source="$BB4_BUILD/OMAReductions/$module.lean"
    lean --root="$BB4_BUILD" -o "$BB4_BUILD/OMAReductions/$module.olean" "$source" \
      > "$BB4_BUILD/OMAReductions/$module.log" 2>&1
  done
  printf "%s\0" "$BB4_BUILD"/BB4Assembly/Group*.lean "$BB4_BUILD/BB4Assembly/Special.lean" |
    xargs -0 -P "$BB4_LANES" -I "{}" bash -c '"'"'
      set -euo pipefail
      source=$1
      module=$(dirname "$source")/$(basename "$source" .lean)
      lean --root="$BB4_BUILD" -o "$module.olean" "$source" > "$module.log" 2>&1
    '"'"' _ "{}"
  lean --root="$BB4_BUILD" "$BB4_BUILD/BB4Assembly/Four.lean" |
    tee "$BB4_BUILD/check-bb4-assembly.log"
'
