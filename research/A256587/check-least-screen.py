"""Construct prime certificates for blocks with late first witnesses."""
from collections import Counter
from math import isqrt


def shift(i):
    return 2*((i+1)*(i+2)//4)


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def forbid(n,offset,p):
    return (4*n+offset)%p==0 and (4*n+offset)%(p*p)!=0


def progression(height,length):
    offsets = {4*j+d-4*shift(i) for j in range(length) for i in range(height)
               for d in ((7,) if j%2==0 else (1,3,9))}
    remaining = set(offsets)
    residues = []
    for p in range(5,2*height+6,6):
        if not prime(p): continue
        # At the first level pick the largest group. At the next level
        # avoid the most frequent surviving square-divisibility lift.
        inv = pow(4,-1,p*p)
        starts = Counter((-a*inv)%p for a in remaining)
        if not starts: break
        seed = max(starts, key=lambda r:(starts[r],-r))
        lifts = Counter((-a*inv)%(p*p) for a in remaining if (-a*inv)%p==seed)
        best = min(range(seed,p*p,p),key=lambda r:(lifts[r],r))
        residues.append((p,best))
        remaining={a for a in remaining if not forbid(best,a,p)}
    p=2*height+7
    for a in sorted(remaining):
        while p%3!=2 or not prime(p): p+=1
        residues.append((p,((p-a)*pow(4,-1,p*p))%(p*p)))
        p+=1
    n,modulus=0,2
    for p,r in residues:
        q=p*p
        n+=modulus*((r-n)*pow(modulus,-1,q)%q)
        modulus*=q
    if n<height**2: n+=((height**2-n+modulus-1)//modulus)*modulus
    assert n%2==0 and n>=height**2
    assert len(set(p for p,_ in residues))==len(residues)
    for a in offsets:
        assert any(prime(p) and p%3==2 and forbid(n,a,p) and modulus%(p*p)==0
                   for p,_ in residues)
    return n,modulus


def small_pair():
    n=980554
    for t in (n,n+1):
        for i in range(14):
            m=t-shift(i)
            ok=False
            for d in ((7,) if t%2==0 else (1,3,9)):
                target=4*m+d
                ok|=any(isqrt(target-3*v*v)**2==target-3*v*v
                        for v in range(isqrt(target//3)+1))
            assert ok==(i==13)
    print('both inputs 980554 and 980555 have first index 13')


if __name__=='__main__':
    small_pair()
    for h,l in ((8,2),(32,4),(128,8)):
        n,modulus=progression(h,l)
        print('excluded prefix',h,'for block of',l,'inputs;',
              'representative digits',len(str(n)),'modulus digits',len(str(modulus)))
        if h==8: print('even start',n,'period',modulus)
