"""Generate Lean replay chunks from independently validated binary actions."""

import argparse
from pathlib import Path
import runpy

helper = runpy.run_path(str(Path(__file__).with_name('audit-residues.py')))
geometry = helper['geometry']
initial = helper['initial']
transitions = helper['transitions']


def state_term(frontier):
    return '['+', '.join(f'⟨{list(reds)}, {blue:#x}⟩' for reds, _, blue in reversed(frontier))+']'


def chunk_data(n, allowed, data, chunk, triples, rows):
    start = state_term([initial(n, allowed)])
    for i, (action, kind, frontier) in enumerate(transitions(n, allowed, data, triples, rows), 1):
        if i % chunk == 0 or i*2 == len(data):
            low = ((i-1)//chunk)*chunk
            payload = int.from_bytes(data[2*low:2*i], 'little')
            yield i-low, payload, state_term(frontier)
    return start


def make_branch(n, source, out, block_size, chunk_size, triples, rows):
    allowed = int(source.stem)
    residue = allowed.bit_length()-1
    assert allowed == 63 | (1 << residue) and 6 <= residue <= 18
    data = source.read_bytes()
    steps = list(chunk_data(n, allowed, data, chunk_size, triples, rows))
    assert steps[-1][2] == '[]'
    namespace = f'GreenSparse.Residues.Mask{allowed}'
    module = 'Occupied'
    initial_state = state_term([initial(n, allowed)])
    for j in range(0, len(steps), block_size):
        name = f'Mask{allowed}Block{j//block_size:04}'
        contents = [
            f'import {module}', '', '/-! Generated replay of accepted residue-mask actions. -/',
            '', f'namespace {namespace}', '', 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 0', '',
        ]
        if j == 0:
            contents.extend([f'def state0 : List State := {initial_state}', ''])
        for i, (count, payload, end) in enumerate(steps[j:j+block_size], j+1):
            contents.extend([
                f'def state{i} : List State := {end}', '',
                f'theorem step{i} : Preserves {n} state{i-1} state{i} :=',
                f'  preserves_of_replay (fuel := {count}) (data := {payload:#x}) (by decide +kernel)', '',
                f'theorem through{i} : Preserves {n} state0 state{i} :=',
                '  ' + (f'through{i-1}.trans step{i}' if i > 1 else 'step1'), '',
            ])
        if j+block_size >= len(steps):
            contents.extend([
                f'theorem refuted {{w : ℕ → Bool}} (hr : NoRedTriple w {n}) (hh : AllProgressionsHit w {n})',
                f'    (h : ∀ i < {n}, w i = true → i%19 < 6 ∨ i%19 = {residue}) : False := by',
                f'  have hb : initialMask {n} {residue} = {initial(n,allowed)[2]:#x} := by decide +kernel',
                f'  have hs := initial_compatible h',
                f'  rw [hb] at hs',
                f'  have impossible := through{len(steps)} w hr hh ⟨_, by simp [state0], hs⟩',
                f'  simpa [Possibility, state{len(steps)}] using impossible', '',
            ])
        contents.extend([f'end {namespace}', '', ])
        (out/f'{name}.lean').write_text('\n'.join(contents))
        module = name
    return module, allowed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('length', type=int)
    ap.add_argument('certificates', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--chunk', type=int, default=512)
    ap.add_argument('--module', type=int, default=16)
    ap.add_argument('--mask', type=int, action='append')
    a = ap.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    triples, rows = geometry(a.length, extended=True)
    sources = sorted(a.certificates.glob('*.bin'), key=lambda p: int(p.stem))
    if a.mask:
        sources = [p for p in sources if int(p.stem) in a.mask]
    endings = [
        make_branch(a.length, p, a.output, a.module, a.chunk, triples, rows)
        for p in sources
    ]
    imports = '\n'.join(f'import {module}' for module, _ in endings)
    if not a.mask:
        assert a.length == 348 and len(endings) == 13
        branches = '\n'.join(f'  · exact Mask{mask}.refuted hr hh hs' for _, mask in endings)
        (a.output/'ResidueResult.lean').write_text(f"""{imports}

/-! Lower bound for the number of occupied red residues. -/

namespace GreenSparse.Residues

theorem at_least_eight {{w : ℕ → Bool}} (hr : NoRedTriple w 348)
    (hh : AllProgressionsHit w 348) : 8 ≤ (occupied w 348).card := by
  by_contra! h
  obtain ⟨r, hmin, hmax, hs⟩ := small_support hh (by omega)
  interval_cases r
{branches}

end GreenSparse.Residues

#print axioms GreenSparse.Residues.at_least_eight
""")
    print(len(endings), sum(1 for _ in a.output.glob('*Block*.lean')))


if __name__ == '__main__':
    main()
