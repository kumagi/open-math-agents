#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for n in check-weight-eight-gaps verify-weight-eight-witnesses; do
  "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -pedantic "$src/$n.cpp" -o "$work/$n"
done
"$work/check-weight-eight-gaps" 268435456 536870912 --stream 2> "$work/generator.log" |
  "$work/verify-weight-eight-witnesses" 268435456 > "$work/verified.log"
cmp "$work/generator.log" "$src/weight-eight-gap-range.log"
cmp "$work/verified.log" "$src/weight-eight-gap-independent.log"
cat "$work/generator.log" "$work/verified.log"
