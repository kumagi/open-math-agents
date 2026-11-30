"""Propose Lucas certificates for the two length-20 Cunningham chains."""

import argparse
from math import prod
from pathlib import Path
from sympy import factorint, isprime


STARTS = {1: 75949683268775452969189499, -1: 3352894966466100254851081}
LENGTH = 20


def emit(output):
    certs = {}
    terminals = []
    chains = []
    for step, start in STARTS.items():
        chain = [2**i * (start + step) - step for i in range(LENGTH+1)]
        chains.append(chain)
        for composite in ((start-step)//2, chain[-1]):
            factors = factorint(composite)
            divisor = next(int(q) for q in sorted(factors) if 1 < q < composite)
            assert composite % divisor == 0
            terminals.append((step, composite, divisor))

    def visit(p):
        if p == 2 or p in certs:
            return
        assert isprime(p), p
        factorization = factorint(p-1)
        factors = sorted(int(q) for q, exponent in factorization.items() for _ in range(exponent))
        assert prod(factors) == p-1
        distinct = sorted(set(factors))
        for q in distinct:
            visit(q)
        base = 2
        while pow(base, p-1, p) != 1 or any(pow(base, (p-1)//q, p) == 1 for q in distinct):
            base += 1
        certs[p] = (base, factors)

    for chain in chains:
        for q in chain[:-1]:
            visit(q)

    code = [
        "import Pratt", "", "/-! Kernel checks of the generated Lucas certificates. -/", "", "namespace CunninghamCertificates", "",
        "open CunninghamPratt", "", "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 0", "",
        "theorem prime_2 : Nat.Prime 2 := by decide", "",
    ]
    for p, (base, factors) in sorted(certs.items()):
        encoded = "[" + ", ".join(map(str, factors)) + "]"
        proof = "(by simp)"
        for factor in reversed(factors):
            proof = f"eachCons ⟨prime_{factor}, {proof}⟩"
        code.extend([
            f"theorem prime_{p} : Nat.Prime {p} := by",
            f"  refine certify {p} {base} {encoded} (by decide +kernel) ?_",
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            f"  exact {proof}", "",
        ])
    code.extend(["end CunninghamCertificates", ""])
    output.write_text("\n".join(code))
    for step, composite, divisor in terminals:
        print("composite", step, composite, divisor, sep="\t")
    print("prime certificates", len(certs)+1, sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    emit(parser.parse_args().output)
