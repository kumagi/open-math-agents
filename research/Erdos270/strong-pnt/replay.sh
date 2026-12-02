#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
envdir="${1:?pass the configured lean directory of the pinned openai/math checkout}"
envdir="$(cd "$envdir" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src/JumpPrerequisites.lean" "$src/StrongPNTBridge.lean" "$work/"
sed '1s/^import Recurrent$/import JumpPrerequisites/' "$src/../JumpBound.lean" > "$work/JumpBound.lean"
cp "$src/../EntropyJump.lean" "$src/../DyadicOrder.lean" "$src/../HalfLinear.lean" "$src/DyadicIrrational.lean" "$work/"
cd "$envdir"
export LEAN_PATH="$work"
for module in JumpPrerequisites JumpBound EntropyJump StrongPNTBridge DyadicOrder HalfLinear DyadicIrrational; do
  lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean"
done
