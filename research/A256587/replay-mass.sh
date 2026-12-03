#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the configured formal-conjectures checkout}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for n in Centers RayFamily OddPolygonal RotationGeometry EvenRotation Sector WeightedShells ShellMass DyadicLaw MedianProduct TernaryLaw ScreenTriangles ScreenCoverage LeastScreen CompositeLaw WeightedDescent SquareExceptions SquareConstruction SquareFloorBridge DepthRecord PairedRotation WeightNine OddProgressions EvenClasses WeightTwo WeightTwoThree WeightFive BinarySquareEight; do cp "$src/$n.lean" "$work/"; done
sed -n '/^import Mathlib/,/^end A256587WeightedLegendre/p' "$src/weight-legendre.lean" > "$work/LegendreBase.lean"
python3 "$src/center-certificates.py" "$work" --limit 997
cmp "$src/CenterTable.lean" "$work/CenterTable.lean"
cmp "$src/centers.tsv" "$work/centers.tsv"
cmp "$src/coverage.txt" "$work/coverage.txt"
python3 "$src/check-polygons.py" 1048576
python3 "$src/weighted-table.py"
cd "$fc"
export LEAN_PATH="$work"
for n in Centers OddPolygonal RayFamily CenterTable RotationGeometry EvenRotation Sector WeightedShells ShellMass DyadicLaw MedianProduct TernaryLaw ScreenTriangles ScreenCoverage LeastScreen CompositeLaw WeightedDescent SquareExceptions LegendreBase SquareConstruction SquareFloorBridge DepthRecord PairedRotation WeightNine OddProgressions EvenClasses WeightTwo WeightTwoThree WeightFive BinarySquareEight; do
  lake env lean --root="$work" -o "$work/$n.olean" "$work/$n.lean"
done
