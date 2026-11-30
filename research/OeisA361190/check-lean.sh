#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  printf 'usage: %s FORMAL_CONJECTURES REPOSITORY BUILD_DIRECTORY\n' "$0" >&2
  exit 2
fi
formal=$(cd "$1" && pwd)
repository=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
sources=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$build/OMAStatements"
statement=OMAStatements/S_oeis_a361190
git -C "$repository" show 176c16c33d977d1a0a37d4bbe2aac892673addce:statements/oeis-a361190.lean \
  > "$build/$statement.lean"
r2_source=$(printenv A361190_R2_SOURCE || true)
if [[ -n "$r2_source" ]]; then
  cp "$r2_source" "$build/R2Reference.lean"
fi
cd "$formal"
lake env bash -s -- "$sources" "$build" "$statement" <<'CHECK'
set -euo pipefail
sources=$1
build=$2
statement=$3
export LEAN_PATH="$build:$LEAN_PATH"
lean --root="$build" -o "$build/$statement.olean" "$build/$statement.lean"
for name in EmbeddedKernel EndpointTail Exponent WordBlocks PosBridge BlockCounts \
    FromDecomposition PathCounts Excursions BlockWalk TailWords ExcursionData ExactDecomposition; do
  lean --root="$sources" -o "$build/$name.olean" "$sources/$name.lean"
done
if [[ -f "$build/R2Reference.lean" ]]; then
  lean --root="$build" -o "$build/R2Reference.olean" "$build/R2Reference.lean"
  lean --root="$sources" "$sources/R2Compatibility.lean"
fi
CHECK
