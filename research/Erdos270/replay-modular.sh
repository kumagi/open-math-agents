#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the configured formal-conjectures checkout}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src/strong-pnt/JumpPrerequisites.lean" "$work/"
sed '1s/^import Recurrent$/import JumpPrerequisites/' "$src/JumpBound.lean" > "$work/JumpBound.lean"
for name in ModularTail CompleteTest FareyPrefix; do cp "$src/$name.lean" "$work/"; done
cp "$src/generate-brackets.py" "$work/"
cd "$fc"
export LEAN_PATH="$work"
python3 "$work/generate-brackets.py"
for name in JumpPrerequisites JumpBound ModularTail CompleteTest FareyPrefix SqrtPrefix256 SqrtPrefix1024 LogPrefix1024; do
  lake env lean --root="$work" -o "$work/$name.olean" "$work/$name.lean"
done
