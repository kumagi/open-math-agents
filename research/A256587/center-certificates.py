"""Generate homogeneous witnesses for the unscreened centers of A256587."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def is_prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def permitted(limit, residues):
    for base in range(0,limit+1,16):
        for r in residues:
            if base+r<=limit:
                yield base+r


def witness(d):
    target = d*d%16
    a_res = [r for r in range(1,16,2) if r*r%16==target]
    b_res = [r for r in range(1,16,2) if r*r%32==(d*d+16)%32]
    for a in permitted(d,a_res):
        rem = 3*d*d-a*a
        for b in permitted(isqrt(rem//2),b_res):
            if b<a or b<3:
                continue
            c=isqrt(rem-b*b)
            if c>=b and c*c==rem-b*b and c*c%16==target:
                return a,b,c
    return None


def verify(d, row):
    a,b,c=row
    assert 0<a<=b<=c and a*a+b*b+c*c==3*d*d
    for u in range(1,32,2):
        floors = [(i*u)**2//16 for i in row]
        center=(d*u)**2//16
        assert sum(floors)==3*center and floors[1]%2!=center%2


def run(limit,out):
    rows = {}
    for d in range(3,limit+1,2):
        if d!=15 and not is_prime(d):
            continue
        data=witness(d)
        if data is not None:
            verify(d,data)
            rows[d]=data
    residual=Fraction(1)
    for d in rows:
        assert all(gcd(d,e)==1 for e in rows if e<d)
        residual*=Fraction(d-1,d)
    print(f"limit={limit} witnesses={len(rows)} covered={float(1-residual):.9%}",flush=True)
    print(f"small witnesses {list(rows.items())[:12]}")
    out.mkdir(exist_ok=True)
    (out/"centers.tsv").write_text("d\ta\tb\tc\n"+"".join(f"{d}\t{a}\t{b}\t{c}\n" for d,(a,b,c) in rows.items()))
    (out/"coverage.txt").write_text(f"covered numerator {1-residual}\n")
    src=["import Centers","","/-! Generated verified three-square identities for centered inputs. -/","namespace A256587Centers","","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
    for d,(a,b,c) in rows.items():
        src += [f"private def cert{d} : Witness {d} :=",f"  ⟨{a},{b},{c},by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩"]
    vals=", ".join(map(str,rows))
    src += ["",f"def certifiedDivisors : List ℕ := [{vals}]", "",
        "theorem certified_covers {d k : ℕ} (hd : d ∈ certifiedDivisors) (hdiv : d ∣ 2*k+3)",
        "    (he : Even (term k)) : represented (3*term k) := by","  unfold certifiedDivisors at hd",
        "  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd",
        "  rcases hd with "+" | ".join("rfl" for _ in rows)]
    src += [f"  · exact covers_center cert{d} hdiv he" for d in rows]
    src+= ["", "#print axioms certified_covers", "end A256587Centers"]
    (out/"CenterTable.lean").write_text("\n".join(src)+"\n")


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("--limit",type=int,default=997)
    a=parser.parse_args()
    run(a.limit,a.out)
