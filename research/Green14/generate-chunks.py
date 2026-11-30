"""Split a sparse-color certificate into bounded independent kernel checks."""

import argparse
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Node:
    kind: str
    args: list[int]
    children: list
    size: int


def load(lines):
    kinds, *values = next(lines).split()
    values = list(map(int, values))
    if kinds == 's':
        a, d, count = values
        children = [load(lines) for _ in range(count)]
        return Node(kinds, [a, d], children, 1+sum(c.size for c in children))
    assert kinds in ('b', 'p')
    return Node(kinds, values, [], 1)


def term(node, indent=2):
    a = ' '*indent
    kind, values = node.kind, node.args
    if kind == 'b':
        return a + f'.blocked ({values[0]}, {values[1]})'
    if kind == 'p':
        pairs = ', '.join(f'({x}, {y})' for x, y in zip(values[::2], values[1::2]))
        return a + f'.packed [{pairs}]'
    children = ',\n'.join(term(c, indent+2) for c in node.children)
    return a + f'.split ({values[0]}, {values[1]}) [\n{children}\n{a}]'


def extend_blue(j, red, blue, excluded):
    forced = []
    for i in red:
        if i <= 2*j:
            forced.append(2*j-i)
        if j <= 2*i:
            forced.append(2*i-j)
        if (i+j) % 2 == 0:
            forced.append((i+j)//2)
    return forced + excluded + blue


def certificate_blocks(tree, n, cap, max_chunk, fast, initial_red, initial_blue):
    checker = "refuted_of_fastCheck" if fast else "refuted_of_check"
    blocks = []

    def visit(node, red, blue):
        if node.size <= max_chunk:
            i = len(blocks)
            clause = (f"def certificate{i} : Certificate :=\n{term(node)}\n\n" +
                      f"theorem refuted{i} : Refuted {n} {cap} {red} {blue} :=\n" +
                      f"  {checker} (fuel := {cap+2}) (cert := certificate{i}) (by decide +kernel)")
            blocks.append((node.size, clause))
            return i
        assert node.kind == 's'
        a, d = node.args
        sites = [a+j*d for j in range(19)]
        assert 0 < d and sites[-1] < n and set(sites).isdisjoint(red)
        choices = [j for j in sites if j not in blue]
        assert len(choices) == len(node.children)
        excluded = []
        refs = []
        for j, child in zip(choices, node.children):
            refs.append(visit(child, [j]+red, extend_blue(j, red, blue, excluded)))
            excluded.insert(0, j)
        i = len(blocks)
        kids = ', '.join(f'refuted{j}' for j in refs)
        clause = (f"theorem refuted{i} : Refuted {n} {cap} {red} {blue} :=\n" +
                  f"  refuted_of_split (p := ({a}, {d})) (by decide) (by decide)\n" +
                  f"    ⟨{kids}, True.intro⟩")
        blocks.append((1, clause))
        return i

    endpoint = visit(tree, initial_red, initial_blue)
    return blocks, endpoint


def write_modules(out, blocks, size, dependency, stem, namespace):
    index = 0
    module = dependency
    clauses, module_size = [], 0
    for cost, clause in blocks + [(size+1, "")]:
        if module_size + cost > size and clauses:
            name = f"{stem}Block{index:04}"
            prefix = (
                f"import {module}\n\n/-! Generated bounded certificate checks. -/\n\n"
                f"namespace {namespace}\n\nset_option maxRecDepth 30000\n"
                "set_option maxHeartbeats 0\n\n"
            )
            (out/f'{name}.lean').write_text(prefix+'\n\n'.join(clauses)+f'\n\nend {namespace}\n')
            clauses, module_size = [], 0
            module, index = name, index+1
        clauses.append(clause)
        module_size += cost
    return module, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("length", type=int)
    parser.add_argument("cap", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--chunk", type=int, default=80)
    parser.add_argument("--module", type=int, default=400)
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--parallel-root", action="store_true")
    args = parser.parse_args()
    n, cap = args.length, args.cap
    lines = iter(args.trace.read_text().splitlines())
    tree = load(lines)
    assert next(lines, None) is None
    args.output.mkdir(parents=True, exist_ok=True)
    dependency = 'SparseFast' if args.fast else 'Sparse'
    if not args.parallel_root:
        blocks, end = certificate_blocks(tree, n, cap, args.chunk, args.fast, [], [])
        module, module_count = write_modules(args.output, blocks, args.module, dependency, 'Proof', 'GreenSparse')
        imports = f"import {module}"
        root_proof = ""
        endpoint = f"refuted{end}"
        check_count = len(blocks)
    else:
        assert tree.kind == 's' and len(tree.children) == 19
        a, step = tree.args
        excluded = []
        modules, endpoints = [], []
        check_count, module_count = 1, 0
        for index, child in enumerate(tree.children):
            site = a+index*step
            stem = f"Child{index:02}"
            blocks, end = certificate_blocks(child, n, cap, args.chunk, args.fast, [site], excluded[:])
            module, count = write_modules(args.output, blocks, args.module, dependency,
                                          stem, f"GreenSparse.{stem}")
            modules.append(module)
            endpoints.append(f"{stem}.refuted{end}")
            check_count += len(blocks)
            module_count += count
            excluded.insert(0, site)
        imports = '\n'.join(f"import {module}" for module in modules)
        choices = ', '.join(endpoints)
        root_proof = (f"theorem root : Refuted {n} {cap} [] [] :=\n"
                      f"  refuted_of_split (p := ({a}, {step})) (by decide) (by decide)\n"
                      f"    ⟨{choices}, True.intro⟩\n\n")
        endpoint = "root"
    n, cap = args.length, args.cap
    (args.output/'Result.lean').write_text(f"""{imports}

/-! Result of the fully checked sparse-color certificate. -/

namespace GreenSparse

{root_proof}theorem lowerBound{n} {{w : ℕ → Bool}} (hr : NoRedTriple w {n}) (hh : AllProgressionsHit w {n}) :
    {cap} < (redSites w {n}).card :=
  lower_bound_of_refuted hr hh {endpoint}

end GreenSparse

#print axioms GreenSparse.lowerBound{n}
""")
    print(f"{tree.size} search nodes, {check_count} separate checks, {module_count} Lean modules")


if __name__ == "__main__":
    main()
