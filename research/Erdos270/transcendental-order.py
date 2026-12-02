"""Construct one computable transcendental Erdős 270 series after any binary prefix."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import count, islice, product
from math import gcd, prod


def rising(start, length):
    return prod(range(start, start + length))


@dataclass(frozen=True)
class Prefix:
    bits: str = ""
    partial: Fraction = Fraction()

    def child(self, bit):
        k = len(self.bits)
        value = self.partial
        if k:
            # The even order at j=2k is k+2, independently of this bit.
            value += Fraction(1, rising(2*k+1, k+2))
        value += Fraction(1, rising(2*k+2, k+2+bit))
        return Prefix(self.bits + str(bit), value)

    def upper_width(self):
        length = len(self.bits)
        if not length:
            raise ValueError("one bit is required")
        return Fraction(1, (length+1) * rising(2*length+1, length+1))


def certified(prefix, coefficients):
    value = Fraction()
    for a in reversed(coefficients):
        value = value * prefix.partial + a
    mass = sum(i * abs(a) for i, a in enumerate(coefficients))
    return abs(value) > mass * prefix.upper_width()


def longer_certificate(prefix, polynomial):
    """Breadth first, with Thue–Morse bits preferred at equal length."""
    level = [prefix]
    while level:
        next_level = []
        for word in level:
            first = len(word.bits).bit_count() % 2
            for bit in (first, 1-first):
                child = word.child(bit)
                if certified(child, polynomial):
                    return child
                next_level.append(child)
        level = next_level


def polynomials():
    """Primitive, positive-leading integer polynomials of every positive degree."""
    for shell in count(2):
        for degree in range(1, shell):
            height = shell-degree
            for leading in range(1, height+1):
                for others in product(range(-height, height+1), repeat=degree):
                    coeff = others + (leading,)
                    if max(map(abs, coeff)) == height and gcd(*coeff) == 1:
                        yield coeff


def replay_word(bits):
    word = Prefix()
    for b in bits:
        word = word.child(int(b))
    return word


def independent_bounds(bits):
    # Direct implementation of the original order, without the pair recurrence.
    n = 2*len(bits)-1
    def order(j):
        return 2+j//2+(j%2 and int(bits[j//2]))
    low = sum((Fraction(1, rising(j+1, order(j))) for j in range(1, n+1)), Fraction())
    r = order(n+1)
    return low, Fraction(1, (r-1)*rising(n+2, r-1))


def run(start_bits, stages):
    prefix = replay_word(start_bits)
    for p in islice(polynomials(), stages):
        prefix = longer_certificate(prefix, p)
        low, width = independent_bounds(prefix.bits)
        assert (low, width) == (prefix.partial, prefix.upper_width())
        # Independent power-sum evaluation of the rational certificate.
        assert abs(sum(a*low**i for i, a in enumerate(p))) > width*sum(
            i*abs(a) for i, a in enumerate(p))
    return prefix


def self_check():
    for length in range(1, 7):
        for bs in product("01", repeat=length):
            w = replay_word("".join(bs))
            assert (w.partial, w.upper_width()) == independent_bounds(w.bits)
    # A polynomial with a root in the first candidate's interval forces backtracking.
    w = Prefix().child(0)
    r = w.partial + w.upper_width()/2
    near = (-r.numerator, r.denominator)
    assert not certified(w, near)
    assert longer_certificate(Prefix(), near).bits == "1"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stages", type=int, default=32)
    parser.add_argument("--prefix", default="")
    args = parser.parse_args()
    if args.stages < 0 or any(b not in "01" for b in args.prefix):
        parser.error("expected nonnegative stage count and a binary prefix")
    self_check()
    result = run(args.prefix, args.stages)
    print(f"stages={args.stages} length={len(result.bits)} bits={result.bits}")
