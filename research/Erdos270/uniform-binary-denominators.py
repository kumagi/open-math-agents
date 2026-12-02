"""Minimum rational denominator in the union of the binary prefix enclosures."""
from fractions import Fraction
from functools import lru_cache
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import argparse
import math
import sys


def load_file(name):
    path = Path(__file__).with_name(name + ".py")
    spec = spec_from_file_location(name, path)
    mod = module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def least_fraction(lo, hi):
    # Batched Stern–Brocot descent for the half-open interval (lo,hi].
    a, b, c, d = 0, 1, 1, 0
    u, v, x, y = lo.numerator, lo.denominator, hi.numerator, hi.denominator
    while True:
        e, f = a+c, b+d
        if e*v <= f*u:
            steps = (b*u-a*v)//(c*v-d*u)
            a += steps*c
            b += steps*d
        elif e*y > f*x:
            steps = (c*y-d*x-1)//(b*x-a*y)
            c += steps*a
            d += steps*b
        else:
            assert b*c-a*d == 1 and a*v <= b*u and x*d < y*c
            return e, f, (a,b,c,d)


@lru_cache(None)
def increments(k):
    even = Fraction(1, math.prod(range(2*k+1, 3*k+3))) if k else Fraction()
    odd = math.prod(range(2*k+2, 3*k+4))
    return even+Fraction(1,odd), even+Fraction(1,odd*(3*k+4))


def minimum(length):
    width = Fraction(1, (length+1)*math.prod(range(2*length+1,3*length+2)))
    best = None
    def walk(k, word, lo):
        nonlocal best
        if k == length:
            hi = lo+width
            e,f,neighbors = least_fraction(lo,hi)
            if best is None or f < best[0]:
                best = (f,e,word,neighbors)
            return
        for bit, extra in enumerate(increments(k)):
            walk(k+1, word*2+bit, lo+extra)
    walk(0,0,Fraction())
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="+")
    args = parser.parse_args()
    gen = load_file("transcendental-order")
    for n in args.lengths:
        if n<=0:
            parser.error("length must be positive")
        f,e,w,near = minimum(n)
        bits = format(w, f"0{n}b")
        s,t = gen.independent_bounds(bits)
        assert s<Fraction(e,f)<=s+t
        print(f"length={n} words={2**n} min_den={f} numerator={e} bits={bits} neighbors={near}",flush=True)
