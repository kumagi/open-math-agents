#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 4 ]]; then
  printf 'usage: %s OPEN_MATH_AGENTS FORMAL_CONJECTURES RESEARCH_DIRECTORY BUILD_DIRECTORY\n' "$0" >&2
  exit 2
fi
oma=$(cd "$1" && pwd)
fc=$(cd "$2" && pwd)
sources=$(cd "$3" && pwd)
build=$(cd "$4" && pwd)
mkdir -p "$build/FormalConjectures/Mathoverflow"
git -C "$oma" show '1f8faa844b826139a525fc196efef86f1812ba2c:proofs/Mathoverflow17560.mathoverflow_17560.variants.with_5.lean' > "$build/SixBase.lean"
[[ $(git -C "$oma" hash-object "$build/SixBase.lean") = 16a5d1eba7ab5b0d23b3f2e1838229aa5bb97585 ]]
cd "$fc"
export LEAN_PATH="$build"
lake env lean --root="$fc" -o "$build/FormalConjectures/Mathoverflow/17560.olean" \
  "$fc/FormalConjectures/Mathoverflow/17560.lean"
lake env lean --root="$build" -o "$build/SixBase.olean" "$build/SixBase.lean"
lake env lean --root="$sources" -o "$build/SolutionMonoid.olean" "$sources/SolutionMonoid.lean"
lake env lean --root="$sources" "$sources/BaseClassification.lean"
