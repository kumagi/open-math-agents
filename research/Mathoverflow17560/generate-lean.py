"""Generate candidate floors and bounded integer certificate checks in Lean."""

import argparse
import math
from pathlib import Path


def blocks(bound, size):
    ratio = math.log(3)/math.log(2)
    for lo in range(1, bound+1, size):
        hi = min(lo+size, bound+1)
        labels = [0 if m & (m-1) == 0 else math.floor(m**ratio) for m in range(lo, hi)]
        yield lo, hi, labels


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('exponent', type=int)
    ap.add_argument('output', type=Path)
    ap.add_argument('--chunk', type=int, default=128)
    ap.add_argument('--module', type=int, default=4)
    args = ap.parse_args()
    bound = 1 << args.exponent
    args.output.mkdir(parents=True, exist_ok=True)
    tables = list(blocks(bound, args.chunk))
    dependency = 'Bounded'
    for start in range(0, len(tables), args.module):
        name = f'BoundsBlock{start//args.module:03}'
        sections = [
            f'import {dependency}', '', '/-! Candidate integers with checked logarithm brackets. -/',
            '', 'namespace TwoBases', '', 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 0', '',
        ]
        for i, (lo, hi, labels) in enumerate(tables[start:start+args.module], start+1):
            sections.append(f'def entries{i} : List ℕ := [')
            for j in range(0, len(labels), 12):
                sections.append('  ' + ', '.join(map(str, labels[j:j+12])) +
                                (',' if j+12 < len(labels) else ']'))
            prev = 'initial' if i == 1 else f'checked{i-1}'
            sections.extend([
                '', f'theorem entries{i}_checked : checkBlock {lo} entries{i} = true := by',
                '  decide +kernel', '',
                f'theorem checked{i} : CheckedBelow {hi} :=',
                f'  extend {prev} (by decide) entries{i}_checked', '',
            ])
        sections.extend(['end TwoBases', ''])
        (args.output/f'{name}.lean').write_text('\n'.join(sections))
        dependency = name
    m = args.exponent
    (args.output/'Result.lean').write_text(f"""import {dependency}

/-! The two-base claim throughout the certified real exponent interval. -/

namespace TwoBases

theorem up_to_{m} {{x : ℝ}} (h : x ≤ {m})
    (hm : ∃ m : ℕ, (2 : ℝ)^x = m) (hn : ∃ n : ℕ, (3 : ℝ)^x = n) :
    ∃ j : ℕ, x = j :=
  bounded_exponent (k := {m}) checked{len(tables)} h hm hn

end TwoBases

#print axioms TwoBases.up_to_{m}
""")


if __name__ == '__main__':
    main()
