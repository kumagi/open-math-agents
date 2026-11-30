"""Generate an independent Lean check of each reported closest case."""

import argparse
import re
from pathlib import Path


def prepare(sources, report, build):
    build.mkdir(parents=True, exist_ok=True)
    log = (sources/'LogCertificate.lean').read_text().replace('TwoBases', 'TwoBasesClose')
    log = log.replace(str(1 << 64), str(1 << 128))
    log = re.sub(r'\b24\b', '42', log)
    log = re.sub(r'\b49\b', '85', log)
    (build/'CloseLogCertificate.lean').write_text(log)
    bounded = (sources/'Bounded.lean').read_text().replace('TwoBases', 'TwoBasesClose')
    bounded = bounded.replace('import LogCertificate', 'import CloseLogCertificate')
    (build/'CloseBounded.lean').write_text(bounded)

    pairs = [tuple(map(int, row.split()[1:3])) for row in report.read_text().splitlines()
             if row.startswith('closest\t')]
    if not pairs:
        raise ValueError('the scan report contains no closest cases')
    if len(pairs) != sum(row.startswith('complete\t') for row in report.read_text().splitlines()):
        raise ValueError('each complete scan shard must have one closest case')

    rows = [
        'import CloseBounded', '', 'namespace TwoBasesClose', '',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
    ]
    count = (len(pairs)+15)//16
    for i in range(count):
        rows.append(f'def rows{i} : List (ℕ × ℕ) := [')
        block = pairs[16*i:16*(i+1)]
        for j,(m,label) in enumerate(block):
            rows.append(f'  ({m}, {label})'+(',' if j+1 < len(block) else ']'))
        rows.extend([
            f'theorem checked{i} : rows{i}.all (fun p => checkRow p.1 p.2) = true := by',
            '  decide +kernel', '',
        ])
    concatenate = ' ++ '.join(f'rows{i}' for i in range(count))
    certs = ', '.join(f'checked{i}' for i in range(count))
    rows.extend([
        f'def closestRows : List (ℕ × ℕ) := {concatenate}',
        '', 'theorem all_closest_checked : closestRows.all (fun p => checkRow p.1 p.2) = true := by',
        f'  simp [closestRows, List.all_append, {certs}]',
        '', 'theorem closest_row_sound {x : ℝ} {m n label : ℕ}',
        '    (hm : (2 : ℝ)^x = m) (hn : (3 : ℝ)^x = n) (h : (m, label) ∈ closestRows) :',
        '    ∃ j : ℕ, x = j :=',
        '  row_sound hm hn (List.all_eq_true.mp all_closest_checked _ h)',
        '', 'end TwoBasesClose', '', '#print axioms TwoBasesClose.all_closest_checked',
        '#print axioms TwoBasesClose.closest_row_sound', '',
    ])
    (build/'CloseCases.lean').write_text('\n'.join(rows))
    (build/'CloseNonpowers.lean').write_text('''import CloseCases

namespace TwoBasesClose

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closest_nonpowers :
    closestRows.all (fun p => decide (p.1 ≠ 2^p.1.log2)) = true := by
  decide +kernel

theorem closest_cases_excluded {x : ℝ} {m label : ℕ} (hm : (2 : ℝ)^x = m)
    (h : (m, label) ∈ closestRows) : ¬ ∃ n : ℕ, (3 : ℝ)^x = n := by
  rintro ⟨n, hn⟩
  obtain ⟨j, rfl⟩ := closest_row_sound hm hn h
  rw [Real.rpow_natCast] at hm
  have he : m = (2 : ℕ)^j := by exact_mod_cast hm.symm
  have hlog : m.log2 = j := by rw [he, Nat.log2_two_pow]
  have hnop : m ≠ 2^m.log2 :=
    of_decide_eq_true (List.all_eq_true.mp closest_nonpowers _ h)
  exact hnop (by simpa only [hlog] using he)

end TwoBasesClose

#print axioms TwoBasesClose.closest_cases_excluded
''')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources', type=Path)
    parser.add_argument('report', type=Path)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    prepare(args.sources, args.report, args.build)
