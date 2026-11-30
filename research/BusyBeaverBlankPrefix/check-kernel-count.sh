#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
  echo 'usage: check-kernel-count.sh formal-conjectures directed|blank [jobs]' >&2
  exit 2
fi
fc=$(cd "$1" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
jobs=${3:-2}
case "$2" in
  directed)
    stem=Directed
    modules=(BlankPrefix Remaining Five FiveCounts Straight DirectedCounts DirectedFinite)
    ;;
  blank)
    stem=Blank
    modules=(BlankPrefix Remaining Five FiveCounts Straight BlankReads PeriodicReads
      TraceGeneration BlankHorizon BlankDecision BlankFinite)
    ;;
  *)
    echo 'expected directed or blank' >&2
    exit 2
    ;;
esac
kind=$2
kernel="$source_dir/$kind-kernel"
python3 "$source_dir/prepare-$kind-lean.py" "$kernel"
cd "$fc"
lake build FormalConjectures.Wikipedia.BusyBeaver
export LEAN_PATH="$source_dir:$kernel"
export kernel
for module in "${modules[@]}"; do
  nice -n 8 lake env lean --root="$source_dir" -o "$source_dir/$module.olean" "$source_dir/$module.lean"
done
printf '%s\n' "$kernel/$stem"Block*.lean | xargs -P "$jobs" -I '{}' bash -c '
  set -e
  file=$1
  stem=${file%.lean}
  nice -n 8 lake env lean --root="$kernel" -o "$stem.olean" "$file" > "$stem.log" 2>&1
' _ '{}'
lake env lean --root="$kernel" "$kernel/${stem}Aggregate.lean"
