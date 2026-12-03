"""Build independent range verifiers and check their coverage and saved output."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FORMS = {(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,2),(2,3)}


def audit(text, first, stop, weighted):
    groups = {}
    group = None
    for line in text.splitlines():
        parts = line.split()
        if parts[0] == "weights":
            group = tuple(map(int, parts[1:]))
            assert group not in groups
        elif parts[0] == "direct":
            assert int(parts[1]) == (0 if weighted else 2)
            assert int(parts[2]) == first-1
            assert group not in groups
            groups[group] = first
        elif parts[0] in ("covered","checked"):
            a,b = map(int,parts[1:3])
            assert a == groups[group] and b >= a
            groups[group] = b+1
        else:
            raise ValueError(line)
    assert set(groups) == (FORMS if weighted else {None})
    assert all(end == stop+1 for end in groups.values())


def run(power):
    with tempfile.TemporaryDirectory() as tmp:
        for source, first, names in (
            ("verify-median-range.cpp",2**15,("median-range-40.log","weighted-range-40.log")),
            ("check-median-gaps.cpp",2**14,("median-ranks-40.log","weighted-gaps-40.log")),
        ):
            exe = Path(tmp)/"check"
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-pthread",
                            str(ROOT/source),"-o",str(exe)],check=True)
            for weighted, name in enumerate(names):
                args = [str(exe),str(power)] + (["weights"] if weighted else [])
                output = subprocess.check_output(args,text=True)
                audit(output,first,2**power+63,weighted)
                if power==40 and output != (ROOT/name).read_text():
                    raise ValueError(f"output mismatch: {name}")
                print(f"{source}, {'weighted' if weighted else 'odd median'}, last={2**power+63}",flush=True)
    output = subprocess.check_output(["python3",str(ROOT/"check-depth-witness.py")],text=True)
    assert output == (ROOT/"depth-witness-check.log").read_text()


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("power",type=int,nargs="?",default=40,choices=range(15,41))
    run(parser.parse_args().power)
