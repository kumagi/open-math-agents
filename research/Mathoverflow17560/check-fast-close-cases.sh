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
for name in CloseLogCertificate CloseBounded CloseFastLog CloseRow; do
  lake env lean --root="$build" -o "$build/$name.olean" "$build/$name.lean" > "$build/check-$name.log" 2>&1 ||
    { cat "$build/check-$name.log"; exit 1; }
done
find "$build" -name 'CloseFastRows*.lean' -print0 | xargs -0 -P 4 -I FILE bash -c '
  set -e
  f=$1
  base=$(basename "$f" .lean)
  nice -n 7 lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/$base.olean" "$f" > "$LEAN_PATH/$base.log" 2>&1 ||
    { cat "$LEAN_PATH/$base.log"; exit 1; }
' _ FILE
lake env lean --root="$build" -o "$build/CloseFastResult.olean" "$build/CloseFastResult.lean" > "$build/check-CloseFastResult.log" 2>&1 ||
  { cat "$build/check-CloseFastResult.log"; exit 1; }
cat "$build/check-CloseFastResult.log"
