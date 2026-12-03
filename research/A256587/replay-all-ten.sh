#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$src"
python3 remaining-weights.py | cmp - regular-coverage.log
python3 remaining-weights.py --certificates | cmp - regular-certificate-data.txt
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -pedantic check-regular-frames.cpp -o "$work/verify"
"$work/verify" < regular-certificate-data.txt | cmp - regular-direct.log
echo 'Both signed residue enumerations and the nine-weight intersection passed.'
