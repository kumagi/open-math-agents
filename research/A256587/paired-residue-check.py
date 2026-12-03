"""Compare the two labeled residue systems at the same reduced norm."""
from math import isqrt
from sys import argv


def inert_factor(q):
    p=3
    while p*p<=q:
        if q%p==0 and p%4==3:
            return True
        while q%p==0:
            q//=p
        p+=2
    return q%4==3


def main(mmax):
    bound=16*mmax+2
    mask=(1<<(bound+1))-1
    roots={r:[x*x for x in range(1,isqrt(bound)+1,2) if x*x%16==r] for r in (1,9)}
    base=sum(1<<v for v in roots[1])
    pairs=0
    for w in roots[9]:
        pairs|=(base<<w)&mask
    systems={}
    for r in (1,9):
        bits=0
        for w in roots[r]:
            if 8*w>bound: break
            bits|=(pairs<<(8*w))&mask
        systems[r]=bits.to_bytes((bound+8)//8,'little')
    counts=[0,0,0]
    off={1:[],9:[]}
    for m in range(1,mmax+1):
        idx=16*m+2
        types=[r for r,data in systems.items() if (data[idx//8]>>(idx%8))&1]
        counts[len(types)]+=1
        w=8*m+1
        q=isqrt(w)
        assert bool(types)==(q*q!=w or inert_factor(q))
        if m%25==3:
            assert len(types)!=1
        if q*q==w:
            assert (9 in types)==(q!=3 and inert_factor(q))
            assert (1 in types)==(q!=9 and inert_factor(q))
        else:
            for r in off:
                if r not in types: off[r].append(m)
    print(f"1 <= m <= {mmax}. Neither, exactly one, both: {counts}")
    for r,misses in off.items():
        print(f"Off-square failures for z^2={r} mod 16: {misses}")


if __name__=='__main__':
    main(int(argv[1]) if len(argv)>1 else 2**19)
