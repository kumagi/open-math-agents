#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
envdir="$(cd "${1:?pass the configured lean directory of the pinned openai/math checkout}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src/../OddTotients.lean" "$src/ThetaDecay.lean" "$src/ScalarDecay.lean" "$work/"
cd "$envdir"
export LEAN_PATH="$work"
for m in OddTotients ThetaDecay ScalarDecay; do
  lake env lean --root="$work" -o "$work/$m.olean" "$work/$m.lean"
done
