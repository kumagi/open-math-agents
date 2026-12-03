#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the configured formal-conjectures checkout}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src/strong-pnt/JumpPrerequisites.lean" "$work/"
sed '1s/^import Recurrent$/import JumpPrerequisites/' "$src/JumpBound.lean" > "$work/JumpBound.lean"
names=(ModularTail BinaryOrders SparseDifference SparseExample EFunctionBase HalfLinearBase PeriodicHalfLinear GeometricGaps PeriodicIncrements PeriodicRank StaircaseDimension PrefixCover GosperBridge)
for name in "${names[@]}"; do cp "$src/$name.lean" "$work/"; done
cd "$fc"
export LEAN_PATH="$work"
for name in JumpPrerequisites JumpBound "${names[@]}"; do
  lake env lean --root="$work" -o "$work/$name.olean" "$work/$name.lean"
done
