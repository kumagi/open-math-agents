"""Generate a checked twin-prime table and witnesses for a finite interval."""

import argparse
from math import isqrt
from pathlib import Path


def sieve(bound):
    limit = 6*bound+1
    prime = bytearray(b'\x01')*(limit+1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i in range(1, bound+1) if prime[6*i-1] and prime[6*i+1]]


def header(imports):
    return [
        *(f'import {imp}' for imp in imports), '', 'namespace TwinSums', '',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
    ]


def write(dst, rows):
    dst.write_text('\n'.join(rows + ['', 'end TwinSums', '']))


def chain(names, join):
    proof = names[0]
    for name in names[1:]:
        proof = f'{join} ({proof}) {name}'
    return proof


def part_list(starts, groups):
    return [starts[i:i+groups] for i in range(0, len(starts), groups)]


def make_table(build, mask, stop):
    write(build/'TwinMask.lean', header(['BoundedWitnesses']) + [f'def mask : ℕ := {mask:#x}'])
    chunks = [(lo, min(512, stop-lo)) for lo in range(0, stop, 512)]
    modules = []
    for idx, group in enumerate(part_list(chunks, 4)):
        name = f'TablePart{idx:03}'
        groups = []
        rows = header(['TwinMask'])
        for lo, size in group:
            rows.extend([
                f'theorem flags{lo} : checkTableBlock mask {lo} {size} = true := by',
                '  decide +kernel', '',
                f'theorem table{lo} : TableRange mask {lo} {lo+size} :=',
                f'  table_block (by decide) flags{lo}', '',
            ])
            groups.append(f'table{lo}')
        end = sum(group[-1])
        rows.extend([
            f'theorem table_{name} : TableRange mask {group[0][0]} {end} :=',
            f'  {chain(groups, "join_table")}',
        ])
        write(build/f'{name}.lean', rows)
        modules.append((name, end))
    rows = header([name for name, _ in modules])
    for i, (name, end) in enumerate(modules):
        proof = f'table_{name}' if i == 0 else f'join_table table_all_{i-1} table_{name}'
        rows.append(f'theorem table_all_{i} : TableRange mask 0 {end} := {proof}')
    rows.extend(['', f'theorem knownTwins : TableRange mask 0 {stop} := table_all_{len(modules)-1}'])
    write(build/'TwinTable.lean', rows)


def make_witnesses(build, start, stop, twin):
    candidates = set(twin)

    def choose(n):
        for i in twin:
            if 2*i > n:
                break
            if n-i in candidates:
                return i
        raise ValueError(f'no witness for {n}')

    chunks = [(lo, [choose(n) for n in range(lo, min(lo+128, stop))])
              for lo in range(start, stop, 128)]
    modules = []
    for idx, group in enumerate(part_list(chunks, 16)):
        name = f'WitnessPart{idx:03}'
        parts = []
        rows = header(['TwinTable'])
        for lo, labels in group:
            rows.append(f'def entries{lo} : List ℕ := [')
            for i in range(0, len(labels), 12):
                text = ', '.join(map(str, labels[i:i+12]))
                rows.append('  '+text+(',' if i+12 < len(labels) else ']'))
            rows.extend([
                '', f'theorem witnesses{lo} : checkWitnesses mask {lo} entries{lo} = true := by',
                '  decide +kernel', '',
                f'theorem covered{lo} : Covered {lo} {lo+len(labels)} :=',
                f'  witness_block knownTwins (by decide) (by decide) witnesses{lo}', '',
            ])
            parts.append(f'covered{lo}')
        end = group[-1][0]+len(group[-1][1])
        rows.extend([
            f'theorem cover_{name} : Covered {group[0][0]} {end} :=',
            f'  {chain(parts, "join_covered")}',
        ])
        write(build/f'{name}.lean', rows)
        modules.append((name, end))
    rows = header([name for name, _ in modules])
    for i, (name, end) in enumerate(modules):
        proof = f'cover_{name}' if i == 0 else f'join_covered covered_all_{i-1} cover_{name}'
        rows.append(f'theorem covered_all_{i} : Covered {start} {end} := {proof}')
    name = f'twin_sums_{start}_through_{stop-1}'
    rows.extend([
        '', f'theorem {name} (n : ℕ) (hlo : {start} ≤ n) (hhi : n ≤ {stop-1}) : Represents n :=',
        f'  covered_all_{len(modules)-1} n hlo (by omega)', '', 'end TwinSums', '',
        f'#print axioms TwinSums.{name}', '',
    ])
    (build/'Result.lean').write_text('\n'.join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('end', type=int)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    if not 2 <= args.start <= args.end < (1026**2-1)//6:
        parser.error('expected a positive interval within the primality-check bound')
    build = args.build
    build.mkdir(parents=True, exist_ok=True)
    twin = sieve(args.end)
    raw = bytearray((args.end+8)//8)
    for i in twin:
        raw[i//8] |= 1 << (i % 8)
    make_table(build, int.from_bytes(raw, 'little'), args.end+1)
    make_witnesses(build, args.start, args.end+1, twin)


if __name__ == '__main__':
    main()
