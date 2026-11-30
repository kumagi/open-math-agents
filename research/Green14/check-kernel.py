"""Compile checked GreenSparse certificate blocks with the pinned Lean toolchain."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess


def compile_file(source, build, root=None):
    print(f"Checking {source.name}", flush=True)
    params = ['lean', f'--root={root or build}', '-o', str(build/(source.stem+'.olean')), str(source)]
    subprocess.run(params, check=True)


def compile_chain(chain, build):
    for source in chain:
        compile_file(source, build)


def inner(research, build, jobs, residues):
    modules = ('Sparse', 'SparseFast', 'Intervals')
    if residues:
        modules += ('ResidueReplay', 'Occupied')
    for module in modules:
        compile_file(research/(module+'.lean'), build, research)
    groups = {}
    for source in sorted(build.glob('*Block*.lean')):
        group = source.name.split('Block', 1)[0]
        groups.setdefault(group, []).append(source)
    assert groups
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        tasks = [workers.submit(compile_chain, chain, build) for chain in groups.values()]
        for task in tasks:
            task.result()
    compile_file(build/('ResidueResult.lean' if residues else 'Result.lean'), build)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('formal_conjectures', type=Path)
    parser.add_argument('research', type=Path)
    parser.add_argument('build', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--residues', action='store_true')
    parser.add_argument('--inner', action='store_true', help=argparse.SUPPRESS)
    a = parser.parse_args()
    assert a.jobs >= 1
    external, research, build = map(Path.resolve, (a.formal_conjectures, a.research, a.build))
    if a.inner:
        inner(research, build, a.jobs, a.residues)
    else:
        env = dict(os.environ)
        env['LEAN_PATH'] = str(build)
        subprocess.run(
            ['lake', 'env', 'python3', str(Path(__file__).resolve()), str(external), str(research),
             str(build), '--jobs', str(a.jobs), '--inner'] + (['--residues'] if a.residues else []),
            cwd=external, env=env, check=True
        )


if __name__ == '__main__':
    main()
