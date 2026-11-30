"""Generate an exact, kernel-checkable table and bounded A248197 witnesses."""

import argparse
from math import isqrt
from pathlib import Path


def primes_through(limit):
    marked = bytearray(b"\x01") * (limit + 1)
    marked[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if marked[p]:
            marked[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    return [p for p, prime in enumerate(marked) if prime]


def lean_list(name, values):
    out = [f"def {name} : List ℕ := ["]
    for i in range(0, len(values), 14):
        out.append("  " + ", ".join(map(str, values[i:i+14])) +
                   ("," if i+14 < len(values) else "]"))
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("limit", type=int)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    witness = {}
    for line in a.report.read_text().splitlines():
        row = line.split()
        if not row:
            continue
        if row[0] == "witness":
            row = row[1:]
        if row[0].isdigit():
            n, m = map(int, row[:2])
            witness[n] = m
    m = max(a.limit, max(witness[i] for i in range(1, a.limit+1)))
    sieve_limit = 100
    while True:
        primes = primes_through(sieve_limit)
        if len(primes) >= m and len(primes) >= primes[m-1]:
            break
        sieve_limit *= 2
    primes = primes[:primes[m-1]]
    text = [
        "import PrimeTable", "import Restrictions", "",
        "namespace A248197", "", "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0", "",
        lean_list("primes", primes), "", lean_list("witnesses", [witness[i] for i in range(1, a.limit+1)]),
        "", f"def limit : ℕ := {a.limit}", "", "end A248197", "",
    ]
    a.output.write_text("\n".join(text))


if __name__ == "__main__":
    main()
