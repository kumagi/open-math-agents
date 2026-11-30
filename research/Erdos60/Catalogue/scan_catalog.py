"""Audit single-edge extensions of listed C4-free extremal graphs."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import tarfile


ARCHIVE_SHA256 = "33949dfb39db6cdab417aca744a1ffc39ea3f36cdb78fcf2faddda644d67ea0a"
COUNTS = [
    (4, 4, 1), (5, 6, 1), (6, 7, 4), (7, 9, 5), (8, 11, 5),
    (9, 13, 10), (10, 16, 2), (11, 18, 11), (12, 21, 3), (13, 24, 2),
    (14, 27, 1), (15, 30, 2), (16, 33, 2), (17, 36, 1), (18, 39, 1),
    (19, 42, 5), (20, 46, 1), (21, 50, 1), (22, 52, 13), (23, 56, 1),
    (24, 59, 20), (25, 63, 9), (26, 67, 8), (27, 71, 7), (28, 76, 1),
    (29, 80, 2), (30, 85, 1), (31, 90, 1), (32, 92, 9), (33, 96, 18),
    (34, 102, 1), (35, 106, 1), (36, 110, 5), (37, 113, 11),
]
SAMPLES = [
    (38, 117, 20, "955c40024e50da8c3809c38bb4b08e893f7ed24396d219b2c5565649efe0391d"),
    (39, 122, 1, "07ab494d2042579e1c03496b7017afa8fdeeca3a1ebb76cb94022a898ec5bc85"),
    (40, 127, 2, "8d3136c998ba734a6e067ba59a27cdfb35958aaaddfce71db209e1eec17e664c"),
]


def parse_sparse6(line):
    """Decode an ordinary sparse6 row with at most 62 vertices."""
    if not line.startswith(":"):
        raise ValueError("Expected ordinary sparse6")
    n = ord(line[1]) - 63
    if not 0 < n <= 62 or any(not 63 <= ord(c) <= 126 for c in line[2:]):
        raise ValueError("Unsupported sparse6 row")
    width = (n - 1).bit_length() + 1
    bits = "".join(f"{ord(c) - 63:06b}" for c in line[2:])
    adj = [0] * n
    v = 0
    for i in range(0, len(bits) - width + 1, width):
        block = bits[i : i + width]
        v += int(block[0])
        x = int(block[1:], 2)
        if max(v, x) >= n:
            break
        if x > v:
            v = x
        else:
            if x == v or adj[x] & (1 << v):
                raise ValueError("Unexpected loop or repeated edge")
            adj[x] |= 1 << v
            adj[v] |= 1 << x
    return adj


def cycles_by_codegrees(adj):
    total = 0
    for a, b in combinations(adj, 2):
        c = (a & b).bit_count()
        total += c * (c - 1) // 2
    if total % 2:
        raise ValueError("Inconsistent opposite-pair count")
    return total // 2


def extensions(adj):
    n = len(adj)
    for u, v in combinations(range(n), 2):
        if adj[u] & (1 << v):
            continue
        paths = sum(
            (adj[x] & adj[v]).bit_count()
            for x in range(n)
            if adj[u] & (1 << x)
        )
        extended = adj.copy()
        extended[u] |= 1 << v
        extended[v] |= 1 << u
        if paths != cycles_by_codegrees(extended):
            raise ValueError(f"Path and cycle counts disagree on {u}-{v}")
        yield u, v, paths


def catalogue(path, samples):
    if hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Archive differs from the pinned public version")
    with tarfile.open(path, "r:gz") as archive:
        for n, edges, count in COUNTS:
            member = archive.extractfile(f"c4_n{n}e{edges}.s6")
            if member is None:
                raise ValueError(f"Missing catalogue for order {n}")
            rows = member.read().decode("ascii").splitlines()
            if len(rows) != count or len(set(rows)) != count:
                raise ValueError(f"Inconsistent catalogue size at order {n}")
            yield n, edges, rows, "complete"
    if samples is not None:
        for n, edges, count, digest in SAMPLES:
            data = (samples / f"c4_n{n}e{edges}.some.s6").read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Sample file differs from the pinned version at order {n}")
            rows = data.decode("ascii").splitlines()
            if len(rows) != count or len(set(rows)) != count:
                raise ValueError(f"Inconsistent sample size at order {n}")
            yield n, edges, rows, "partial"


def audit(path, witnesses_path, samples):
    print("n\tex\textremizers\textensions\tmin_extension\tone_cycle_extensions\tcatalogue")
    witnesses = []
    for n, edges, rows, scope in catalogue(path, samples):
        histogram = Counter()
        witness = None
        for number, line in enumerate(rows, 1):
            adj = parse_sparse6(line)
            if len(adj) != n or sum(x.bit_count() for x in adj) != 2 * edges:
                raise ValueError(f"Catalogue graph with wrong order or size at {n}")
            if cycles_by_codegrees(adj) != 0:
                raise ValueError(f"Catalogue graph with a 4-cycle at {n}")
            for u, v, count in extensions(adj):
                histogram[count] += 1
                if witness is None or count < witness["cycles"]:
                    witness = {
                        "n": n, "edges": edges + 1, "row": number, "cycles": count,
                        "extremizer_masks": adj, "added_edge": [u, v],
                    }
        if sum(histogram.values()) != len(rows) * (n * (n - 1) // 2 - edges):
            raise ValueError(f"Extension enumeration is incomplete at {n}")
        if min(histogram) == 0:
            raise ValueError(f"Catalogue claims an incorrect extremal number at {n}")
        print(n, edges, len(rows), sum(histogram.values()), min(histogram), histogram[1], scope, sep="\t")
        witnesses.append(witness)
    witnesses_path.write_text(json.dumps(witnesses, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="pinned complete catalogue archive")
    parser.add_argument("witnesses", type=Path, help="destination for witness JSON")
    parser.add_argument("--samples", type=Path, help="directory of optional order 38–40 files")
    args = parser.parse_args()
    audit(args.archive, args.witnesses, args.samples)
