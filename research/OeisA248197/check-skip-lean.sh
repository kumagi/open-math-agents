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
lake env lean --root="$build" -o "$build/SkipBounds.olean" "$build/SkipBounds.lean"
find "$build" -name 'SkipChunk*.lean' -print0 | xargs -0 -P 4 -I FILE bash -c '
  set -e
  f=$1
  base=$(basename "$f" .lean)
  nice -n 8 lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/$base.olean" "$f" > "$LEAN_PATH/$base.log" 2>&1 ||
    { cat "$LEAN_PATH/$base.log"; exit 1; }
' _ FILE
lake env lean --root="$build" "$build/SkipResult.lean"
