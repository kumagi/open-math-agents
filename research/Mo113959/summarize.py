"""Combine the machine-word scan with certified wide-orbit records."""
import argparse
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path


def audit_certificates(path):
    data = json.loads(path.read_text())
    certificates = {int(p): certificate for p, certificate in data["prime_certificates"].items()}
    certified = set()
    for p, (base, factors) in sorted(certificates.items()):
        if p == 2:
            assert [base, factors] == [1, []]
        else:
            assert p > 2 and all(q in certified for q in factors)
            assert prod(factors) == p - 1 and pow(base, p - 1, p) == 1
            assert all(gcd(pow(base, (p - 1) // q, p) - 1, p) == 1 for q in set(factors))
        certified.add(p)
    for n, factors in data["large_term_factors"].items():
        assert int(n) >= 1 << 64 and factors
        assert all(p in certified for p in factors) and prod(factors) == int(n)
    return certified


def combine(scan_path, overflow_path, certificate_path, all_starts):
    lines = scan_path.read_text().splitlines()
    tag, *nums = lines[-1].split()
    assert tag == "complete"
    bound, machine_done, pending, longest, length_start, length_end, greatest, max_start = map(int, nums)
    expected = bound - 1 if all_starts else (bound - 1) // 2
    assert expected == machine_done + pending
    counts = Counter()
    unresolved = set()
    for line in lines[:-1]:
        tag, *values = line.split()
        if tag == "length":
            length, count = map(int, values)
            counts[length] = count
        else:
            assert tag == "unresolved"
            start, _, _ = map(int, values)
            assert start not in unresolved
            unresolved.add(start)
    assert len(unresolved) == pending and sum(counts.values()) == machine_done

    certified = audit_certificates(certificate_path)
    for line in overflow_path.read_text().splitlines():
        tag, start, length, terminal = line.split()
        assert tag == "resolved"
        start, length, terminal = map(int, (start, length, terminal))
        unresolved.remove(start)
        assert terminal in certified
        counts[length] += 1
        if (length, -start) > (longest, -length_start):
            longest, length_start, length_end = length, start, terminal
        if (terminal, -start) > (greatest, -max_start):
            greatest, max_start = terminal, start
    assert not unresolved and sum(counts.values()) == expected
    return counts, (bound, expected, pending, longest, length_start, length_end, greatest, max_start)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("overflow", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    counts, summary = combine(args.scan, args.overflow, args.certificates, args.all)
    for i in range(max(counts) + 1):
        print("length", i, counts[i], sep="\t")
    print("complete", *summary, sep="\t")
