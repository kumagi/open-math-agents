"""Generate candidate floors and bounded integer certificate checks in Lean."""

import argparse
import math
from pathlib import Path

from audit import separates


def blocks(bound, size):
    ratio = math.log(3)/math.log(2)
    for lo in range(1, bound+1, size):
        hi = min(lo+size, bound+1)
        labels = []
        for m in range(lo, hi):
            if m & (m-1) == 0:
                labels.append(0)
                continue
            value = m**ratio
            label = math.floor(value)
            if min(value-label, label+1-value) < max(0.0001, 1e-14 * value):
                candidates = (label, label-1, label+1)
                label = next(n for n in candidates if n > 0 and separates(m, n))
            labels.append(label)
        yield lo, hi, labels


def generate_grid(path):
    values = [2*sum((1 << 64)*(n-1024)**r//((n+1024)**r*r)
                    for r in range(1, 48, 2)) for n in range(1024, 2048)]
    assert all(0 <= value < 1 << 64 for value in values)
    packed = sum(value << (64*i) for i, value in enumerate(values))
    path.write_text(f"""import Bounded
import FastLog

/-! A finite logarithm grid checked against the exact integer series. -/

namespace TwoBases

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def grid : ℕ := {packed:#x}

theorem grid_checked : checkGrid grid = true := by
  decide +kernel

def gridTest : ℕ → ℕ → Bool := checkRowWith (fastLower grid) (fastUpper grid)

theorem grid_sound {{x : ℝ}} {{m n label : ℕ}} (hm : (2 : ℝ)^x = m) (hn : (3 : ℝ)^x = n)
    (h : gridTest m label = true) : ∃ j : ℕ, x = j :=
  row_sound_with (fun _ hn' => fast_bounds grid_checked hn') hm hn h

end TwoBases
""")



def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('exponent', type=int)
    ap.add_argument('output', type=Path)
    ap.add_argument('--chunk', type=int, default=128)
    ap.add_argument('--module', type=int, default=4)
    ap.add_argument('--grid', action='store_true')
    args = ap.parse_args()
    bound = 1 << args.exponent
    args.output.mkdir(parents=True, exist_ok=True)
    tables = list(blocks(bound, args.chunk))
    dependency = 'Grid' if args.grid else 'Bounded'
    if args.grid:
        generate_grid(args.output/'Grid.lean')
    checker = 'checkBlockWith gridTest' if args.grid else 'checkBlock'
    covered = 'CheckedBelowWith gridTest' if args.grid else 'CheckedBelow'
    join = 'extend_with' if args.grid else 'extend'
    initial = '(initial_with gridTest)' if args.grid else 'initial'
    conclusion = 'bounded_exponent_with grid_sound' if args.grid else 'bounded_exponent'
    modules = []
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
            prev = initial if i == 1 else f'checked{i-1}'
            sections.extend([
                '', f'theorem entries{i}_checked : {checker} {lo} entries{i} = true := by',
                '  decide +kernel', '',
                f'theorem checked{i} : {covered} {hi} :=',
                f'  {join} {prev} (by decide) entries{i}_checked', '',
            ])
            if args.grid:
                sections[-3:] = [
                    f'theorem range{i} : CheckedRange gridTest {lo} {hi} :=',
                    f'  range_of_block (by decide) entries{i}_checked', '',
                ]
        if args.grid:
            module_end = min(start+args.module, len(tables))
            joined = f'range{start+1}'
            for i in range(start+2, module_end+1):
                joined = f'join_ranges ({joined}) range{i}'
            lo, _, _ = tables[start]
            _, hi, _ = tables[module_end-1]
            sections.extend([
                f'theorem range_{name} : CheckedRange gridTest {lo} {hi} :=',
                f'  {joined}', '',
            ])
        sections.extend(['end TwoBases', ''])
        (args.output/f'{name}.lean').write_text('\n'.join(sections))
        modules.append(name)
        if not args.grid:
            dependency = name
    m = args.exponent
    imports = '\n'.join(f'import {name}' for name in (modules if args.grid else [dependency]))
    result_checks = ''
    if args.grid:
        checks = []
        for i, name in enumerate(modules):
            _, end, _ = tables[min((i+1)*args.module, len(tables))-1]
            proof = f'range_{name}' if i == 0 else f'join_ranges rangeAll{i-1} range_{name}'
            checks.append(f'theorem rangeAll{i} : CheckedRange gridTest 1 {end} := {proof}')
        checks.append(f'theorem checked{len(tables)} : CheckedBelowWith gridTest {bound+1} :='
                      f' checked_below_of_range rangeAll{len(modules)-1}')
        result_checks = '\n'.join(checks) + '\n\n'
    (args.output/'Result.lean').write_text(f"""{imports}

/-! The two-base claim throughout the certified real exponent interval. -/

namespace TwoBases

set_option maxHeartbeats 0

{result_checks}theorem up_to_{m} {{x : ℝ}} (h : x ≤ {m})
    (hm : ∃ m : ℕ, (2 : ℝ)^x = m) (hn : ∃ n : ℕ, (3 : ℝ)^x = n) :
    ∃ j : ℕ, x = j :=
  {conclusion} (k := {m}) checked{len(tables)} h hm hn

end TwoBases

#print axioms TwoBases.up_to_{m}
""")


if __name__ == '__main__':
    main()
