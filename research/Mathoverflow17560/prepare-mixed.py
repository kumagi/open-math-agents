"""Prepare selected high-precision blocks and join their verified ranges."""

import argparse
import re
from pathlib import Path


def prepare(sources, build, exponent, high):
    modules = sorted(build.glob('BoundsBlock*.lean'),
                     key=lambda file: int(file.stem.removeprefix('BoundsBlock')))
    if not modules:
        raise ValueError('generate the grid bounds before preparing a mixed replay')
    if len(high) != len(set(high)) or not set(high) <= set(range(len(modules))):
        raise ValueError('high-precision blocks must be distinct generated module indices')

    log = (sources/'LogCertificate.lean').read_text().replace('TwoBases', 'TwoBasesHigh')
    log = log.replace(str(1 << 64), str(1 << 80))
    log = re.sub(r'\b24\b', '29', log)
    log = re.sub(r'\b49\b', '59', log)
    (build/'HighLogCertificate.lean').write_text(log)

    bounded = (sources/'Bounded.lean').read_text().replace('TwoBases', 'TwoBasesHigh')
    bounded = bounded.replace('import LogCertificate', 'import HighLogCertificate')
    (build/'HighBounded.lean').write_text(bounded)

    imports = ['import SoundRange']
    proofs = []
    stop = 1
    for i, file in enumerate(modules):
        old = file.stem
        source = file.read_text()
        match = re.search(rf'theorem range_{old} : CheckedRange gridTest (\d+) (\d+)', source)
        if match is None or int(match[1]) != stop:
            raise ValueError(f'nonconsecutive or malformed generated range in {file}')
        stop = int(match[2])
        if i in high:
            name = 'HighBlock'+old.removeprefix('BoundsBlock')
            source = source.replace('import Grid', 'import HighBounded').replace('TwoBases', 'TwoBasesHigh')
            source = source.replace('checkBlockWith gridTest', 'checkBlock')
            source = source.replace('CheckedRange gridTest', 'CheckedRange checkRow')
            (build/f'{name}.lean').write_text(source)
            proof = f'sound_range TwoBasesHigh.row_sound TwoBasesHigh.range_{old}'
        else:
            name = old
            proof = f'sound_range grid_sound range_{old}'
        if i:
            proof = f'join_sound_ranges sound_{i-1} ({proof})'
        imports.append(f'import {name}')
        proofs.append(f'theorem sound_{i} : SoundRange 1 {stop} := {proof}')

    if stop != (1 << exponent)+1:
        raise ValueError(f'generated ranges do not cover all candidates through 2^{exponent}')
    result = [
        *imports, '', 'namespace TwoBases', '', 'set_option maxHeartbeats 0', '', *proofs, '',
        f'theorem up_to_{exponent} {{x : ℝ}} (h : x ≤ {exponent})',
        '    (hm : ∃ m : ℕ, (2 : ℝ)^x = m) (hn : ∃ n : ℕ, (3 : ℝ)^x = n) :',
        '    ∃ j : ℕ, x = j :=',
        f'  bounded_exponent_of_sound_range (k := {exponent}) sound_{len(modules)-1} h hm hn',
        '', 'end TwoBases', '', f'#print axioms TwoBases.up_to_{exponent}', '',
    ]
    (build/'MixedResult.lean').write_text('\n'.join(result))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sources', type=Path)
    parser.add_argument('build', type=Path)
    parser.add_argument('exponent', type=int)
    parser.add_argument('high', nargs='+', type=int)
    args = parser.parse_args()
    prepare(args.sources, args.build, args.exponent, args.high)
