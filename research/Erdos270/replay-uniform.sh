#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the configured formal-conjectures checkout}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src/strong-pnt/JumpPrerequisites.lean" "$work/"
sed '1s/^import Recurrent$/import JumpPrerequisites/' "$src/JumpBound.lean" > "$work/JumpBound.lean"
names=(ModularTail FareyPrefix BinaryOrders UniformBrackets)
for n in "${names[@]}"; do cp "$src/$n.lean" "$work/"; done
python3 "$src/generate-uniform-brackets.py" "$work" 8 12
cd "$fc"
export LEAN_PATH="$work"
for n in JumpPrerequisites JumpBound "${names[@]}"; do lake env lean --root="$work" -o "$work/$n.olean" "$work/$n.lean"; done
for n in 8 12; do
  for leaf in "$work"/Uniform"${n}"Block*.lean; do lake env lean --root="$work" -o "${leaf%.lean}.olean" "$leaf"; done
  lake env lean --root="$work" -o "$work/Uniform${n}.olean" "$work/Uniform${n}.lean"
done
