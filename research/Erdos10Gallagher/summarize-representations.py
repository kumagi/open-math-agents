"""Summarize a byte-per-index exact minimal-power scan by parity."""

import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("limit", nargs="+", type=int)
    args = parser.parse_args()
    bins = [bytes([i]) for i in range(16)]
    limits = sorted(set(args.limit))
    assert limits[-1]+1 == args.scan.stat().st_size
    counts = [[0, 0] for _ in bins]
    first = [None]*len(bins)
    with args.scan.open("rb") as scan:
        assert scan.read(2) == b"\xff\xff"
        start = 2
        for limit in limits:
            while start <= limit:
                block = scan.read(min(2**20, limit+1-start))
                parity = [block[start % 2::2], block[(start+1) % 2::2]]
                added = 0
                for k, byte in enumerate(bins):
                    even, odd = parity[0].count(byte), parity[1].count(byte)
                    if first[k] is None and even+odd:
                        first[k] = start+block.index(byte)
                    counts[k][0] += even
                    counts[k][1] += odd
                    added += even+odd
                assert added == len(block)
                start += len(block)
            for k, (even, odd) in enumerate(counts):
                if even+odd:
                    print(limit, k, even, odd, even+odd, first[k], sep="\t")


if __name__ == "__main__":
    main()
