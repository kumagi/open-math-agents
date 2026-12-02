#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the configured formal-conjectures checkout}" && pwd)"
jobs="${2:-2}"
export LEAN_PATH="$src:$src/power"
cd "$fc"
python3 "$src/generate-trace.py"
for module in PrimeBlocks FiniteBounds FiniteWeight FiniteJoin FiniteTracePower; do
  lake env lean --root="$src" -o "$src/$module.olean" "$src/$module.lean"
done
cert="$src/power"
export cert
for module in FiniteSeed FiniteWeights; do
  lake env lean --root="$cert" -o "$cert/$module.olean" "$cert/$module.lean"
done
for f in "$cert"/FinitePart*.lean; do echo "$f"; done |
  xargs -P "$jobs" -I '{}' bash -ec 'f=$1; lake env lean --root="$cert" -o "${f%.lean}.olean" "$f"' _ '{}'
lake env lean --root="$cert" -o "$cert/FiniteAll.olean" "$cert/FiniteAll.lean"
