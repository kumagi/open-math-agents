#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$src"
python3 weight-transfers.py | cmp - certified-weight-classes.tsv
python3 weight-nine-neighbors.py --membership > "$work/nine" 2> "$work/nine.log"
cmp "$work/nine" weight-nine-membership.txt
cmp "$work/nine.log" weight-nine-neighbors.log
for n in weight-transfers weight-nine-neighbors; do
  "${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -pedantic "check-$n.cpp" -o "$work/$n"
done
python3 weight-transfers.py --frames | "$work/weight-transfers" | cmp - certified-weight-classes.tsv
python3 weight-nine-neighbors.py --frames | "$work/weight-nine-neighbors" | cmp - weight-nine-membership.txt
echo 'All seven periodic sets agree in the CRT and direct verifiers.'
