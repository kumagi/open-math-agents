"""Combine all disjoint residue-tree shards in frontier order."""
import argparse
from collections import Counter
from pathlib import Path


def collect(directory, limit, shards, digits):
    counts = Counter()
    seen_exponents = set()
    frontier = None
    for i in range(shards):
        path = directory / f"{i}.tsv"
        rows = path.read_text().splitlines()
        marker, index, pieces, depth = rows[0].split()
        depth = int(depth)
        if frontier is None:
            frontier = depth
        assert (marker, int(index), int(pieces), depth) == ("shard", i, shards, frontier)
        complete, end, width, listed = rows[-1].split()
        assert complete == "complete" and int(end) == limit and int(width) == digits
        actual = 0
        shard_counts = {}
        for row in rows[1:-1]:
            tag, *values = row.split()
            if tag == "survivor":
                n = int(values[0])
                assert n not in seen_exponents and 0 <= n <= limit
                seen_exponents.add(n)
                actual += 1
                print(row)
            else:
                level, count = map(int, values)
                assert tag == "nodes" and level not in shard_counts
                assert depth <= level <= digits//2 and 0 < count <= 2**level
                shard_counts[level] = count
        assert actual == int(listed)
        assert shard_counts[depth] * shards == 2**depth
        assert sorted(shard_counts) == list(range(depth, max(shard_counts)+1))
        counts.update(shard_counts)
    for level in range(1, frontier):
        counts[level] = 2**level
    for level, count in sorted(counts.items()):
        assert 0 < count <= 2**level
        print(f"nodes\t{level}\t{count}")
    print(f"complete\t{limit}\t{digits}\t{len(seen_exponents)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("limit", type=int)
    parser.add_argument("shards", type=int)
    parser.add_argument("--digits", type=int, default=80)
    args = parser.parse_args()
    collect(args.directory, args.limit, args.shards, args.digits)
