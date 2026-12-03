"""Find small sets of signed orthogonal matrices hitting the requested odd-floor classes."""
from itertools import combinations_with_replacement, permutations, product
from math import isqrt


def dot(a,b): return sum(x*y for x,y in zip(a,b))


def matrices(d):
    rows=[]
    for a,b in product(range(-d,d+1),repeat=2):
        z=d*d-a*a-b*b
        if z<0: continue
        c=isqrt(z)
        if c*c==z: rows.extend({(a,b,c),(a,b,-c)})
    def canonical(row):
        return tuple(-u for u in row) if next(u for u in row if u)<0 else tuple(row)
    out=set()
    for a in rows:
        for b in rows:
            if dot(a,b): continue
            z=[a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
            if any(k%d for k in z):continue
            out.add(tuple(sorted((canonical(a),canonical(b),canonical([k//d for k in z])))))
    return sorted(out)


def choose(d,offsets):
    universe = {(v,r) for v in product(range(1,16,2),repeat=3) for r in offsets
                if (d*d*dot(v,v)-r)%32==16}
    candidates=[]
    for mat in matrices(d):
        hits=set()
        for v,r in universe:
            residues=[dot(row,v)**2%32 for row in mat]
            if all(k>=16 for k in residues) and sum(k%16 for k in residues)==r:
                hits.add((v,r))
        candidates.append((mat,hits))
    chosen=[]
    while universe:
        mat,hits=max(candidates,key=lambda item:len(universe & item[1]))
        if not universe & hits:raise AssertionError((d,len(universe)))
        chosen.append(mat); universe-=hits
    return chosen


if __name__=='__main__':
    for d,rs in [(9,(11,19)),(17,(3,11,19,27))]:
        sel=choose(d,rs)
        print(d,len(sel),sel)
