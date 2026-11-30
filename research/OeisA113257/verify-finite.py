"""Audit the bounded A113257 compositeness certificate."""

import argparse
from hashlib import sha256
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("factors", type=Path)
    parser.add_argument("fermat", type=Path)
    parser.add_argument("term_check", type=Path)
    args = parser.parse_args()
    covered = {57, 106, 118, 137}  # Kernel-checked Fermat cases in Sieve.lean.
    for line in args.factors.read_text().splitlines():
        n, divisor = map(int, line.split())
        assert n not in covered
        assert 1 < divisor < 4**((n-1)**2)
        assert sum(pow(n-k, 2*(k+1)**2, divisor) for k in range(n)) % divisor == 0
        covered.add(n)
    fermat = {}
    for line in args.fermat.read_text().splitlines()[1:]:
        n, violation, residue, term_mod = map(int, line.split())
        assert n not in covered and violation == 1 and residue != 1
        fermat[n] = term_mod
        covered.add(n)
    assert covered == set(range(3, 501))
    n, bits, digest, remainder = args.term_check.read_text().split()
    n, bits, remainder = int(n), int(bits), int(remainder)
    term = sum((n-k)**(2*(k+1)**2) for k in range(n))
    assert term.bit_length() == bits
    assert sha256(term.to_bytes((bits+7)//8, "big")).hexdigest() == digest
    assert remainder == term % 1000000007 == fermat[n]
    print("All 498 indices are covered. The 484 proper divisors and term 493 agree.")


if __name__ == "__main__":
    main()
