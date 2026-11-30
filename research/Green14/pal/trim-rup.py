"""Retain only the RUP additions used by the final empty clause."""
import argparse
import gzip
from pathlib import Path


def steps(path):
    actions = {}
    last = None
    with gzip.open(path, "rb") as trace:
        for line in trace:
            fields = line.split()
            if fields[1] == b"d":
                continue
            index = int(fields[0])
            marker = fields.index(b"0")
            hints = fields[marker + 1 : -1]
            if any(hint.startswith(b"-") for hint in hints):
                raise ValueError("RAT actions need a different trimming rule")
            actions[index] = line
            if marker == 1:
                last = index
                break
    if last is None:
        raise ValueError("missing empty clause")
    kept = set()
    pending = [last]
    while pending:
        i = pending.pop()
        if i in actions and i not in kept:
            kept.add(i)
            fields = actions[i].split()
            start = fields.index(b"0") + 1
            pending.extend(map(int, fields[start:-1]))
    return actions, kept, last


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    actions, kept, end = steps(args.source)
    with args.output.open("wb") as output:
        with gzip.GzipFile(fileobj=output, mode="wb", filename="", mtime=0) as trace:
            for i, line in actions.items():
                if i in kept:
                    trace.write(line)
    print("additions", len(actions), "retained", len(kept), "empty", end, sep="\t")
