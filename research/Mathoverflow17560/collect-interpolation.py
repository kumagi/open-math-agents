"""Join contiguous two-base search shards and audit the reported coverage."""

import argparse
from pathlib import Path


def collect(directory, exponent):
    base = 1 << (exponent - 1)
    stride = base // 128
    lines = []
    total = [0, 0, 0, 0, 0, 0]
    closest = None
    for i in range(128):
        rows = (directory / f"scan-{i}.tsv").read_text().splitlines()
        if len(rows) != 3:
            raise ValueError(f"missing or incomplete shard {i}")
        c, lower, upper, powers, excluded, retries, unresolved = rows[0].split("\t")
        lo, hi, powers, excluded, retries, unresolved = map(
            int, (lower, upper, powers, excluded, retries, unresolved)
        )
        if c != "complete" or (lo, hi) != (base + i * stride + 1, base + (i + 1) * stride):
            raise ValueError(f"invalid interval at shard {i}")
        if powers != int(i == 127) or unresolved or excluded + powers != stride:
            raise ValueError(f"invalid coverage at shard {i}")
        tag, fast, fallback = rows[1].split("\t")
        fast, fallback = int(fast), int(fallback)
        if tag != "interpolated" or min(fast, fallback) < 0 or fast + fallback != excluded:
            raise ValueError(f"invalid method counts at shard {i}")
        kind, m, label, margin = rows[2].split("\t")
        checked_m = int(m)
        if kind != "closest" or not lo <= checked_m <= hi or not int(label) > 0:
            raise ValueError(f"invalid closest point at shard {i}")
        distance = float.fromhex(margin)
        if not 0 < distance < 1:
            raise ValueError(f"invalid interval margin at shard {i}")
        candidate = distance, checked_m, int(label), margin
        closest = candidate if closest is None or candidate < closest else closest
        counts = powers, excluded, retries, unresolved, fast, fallback
        total = [old + count for old, count in zip(total, counts)]
        lines.extend(rows)
    return lines, total, closest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("exponent", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows, total, closest = collect(args.directory, args.exponent)
    args.output.write_text("\n".join(rows) + "\n")
    print("counts", args.exponent, *total, sep="\t")
    print("closest", args.exponent, *closest[1:], sep="\t")


if __name__ == "__main__":
    main()
