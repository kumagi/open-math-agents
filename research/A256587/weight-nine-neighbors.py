"""Exact CRT certificate for the three floor summands of weights 1,1,9."""
from collections import defaultdict
from itertools import combinations_with_replacement, product
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path
import sys

frame_tools = run_path(str(Path(__file__).with_name("choose-dilations.py")))
dot, matrices = frame_tools["dot"], frame_tools["matrices"]
shifts = (11, 19, 27, 83, 91, 99)


def certify(d, k):
    frames = matrices(d)
    for matrix in frames:
        columns = list(zip(*matrix))
        assert all(dot(a, b) == (d*d if i == j else 0)
                   for i,a in enumerate(columns) for j,b in enumerate(columns))
    modulus = 3*d if k == 1 else d
    allowed = defaultdict(list)
    for v in product((1, 3, 5, 7), repeat=3):
        masks = defaultdict(int)
        for j, matrix in enumerate(frames):
            lows = [(k * pow(d, -1, 8) * dot(a,v))**2 % 16 for a in matrix]
            for axis, low in enumerate(lows):
                shift = sum(lows) - low + 9*(9*low % 16)
                masks[shift] |= 1 << (3*j + axis)
        for shift in shifts:
            if (k*k*dot(v,v)-shift) % 16 == 0:
                allowed[shift].append(masks[shift])
    allowed = {r:set(values) for r,values in allowed.items()}
    good = {r:set(range(modulus)) for r in shifts}
    # Signs and permutations of the original three-square representation are free.
    # Normalize its residues at the odd modulus, and retain all eight-adic choices.
    for v in combinations_with_replacement(range(modulus//2+1),3):
        norm = dot(v,v) % modulus
        fitting = 0
        for j, matrix in enumerate(frames):
            out = [dot(row,v) for row in matrix]
            if all(t%d == 0 for t in out):
                for axis, t in enumerate(out):
                    if (k*(t//d)) % 3 == 0:
                        fitting |= 1 << (3*j + axis)
        for r in shifts:
            if norm in good[r] and any(mask & fitting == 0 for mask in allowed[r]):
                good[r].remove(norm)
    period = k*k*modulus
    rows = {r:{n for n in range(period) if (16*n+r)%(k*k)==0
               and ((16*n+r)//(k*k))%modulus in good[r]} for r in shifts}
    return period, rows


def report(pairs):
    period = 1
    attained = set()
    for d,k in pairs:
        mod, rows = certify(d,k)
        hit = set.union(*rows.values())
        newperiod = lcm(period,mod)
        attained = {a for a in range(newperiod) if a%period in attained or a%mod in hit}
        period = newperiod
        print("denominator",d,"input scale",k,"period",mod,"covered",len(hit),
              "combined",len(attained),"/",period,flush=True)
    print("density",Fraction(len(attained),period),flush=True)
    print("classes modulo 45 covered in full", [a for a in range(45)
          if period%45 == 0 and all(n in attained for n in range(a,period,45))])
    return period, attained


pairs = [(15,1),(15,3),(9,1),(9,3),(25,1),(25,3)]


if __name__ == "__main__":
    if sys.argv[1:] == ["--frames"]:
        print(len(pairs))
        for d,k in pairs:
            frames=matrices(d)
            print(d,k,len(frames))
            for matrix in frames:
                print(*(x for row in matrix for x in row))
    elif sys.argv[1:] == ["--membership"]:
        import contextlib
        with contextlib.redirect_stdout(sys.stderr):
            period, attained = report(pairs)
        print("".join("1" if n in attained else "0" for n in range(period)))
    else:
        report(pairs)
