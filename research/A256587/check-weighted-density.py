"""Check exact densities against the unweighted formula and independent local enumeration."""
from fractions import Fraction
from itertools import combinations_with_replacement,product
from pathlib import Path
from runpy import run_path

root=Path(__file__).resolve().parent
weighted=run_path(str(root/'weighted-density.py'))
unweighted=run_path(str(root/'residue-density.py'))['Density']
density=weighted['density']


def local_fraction(weights,m,res,p,h):
    q=p**h
    constraint=p**weighted['valuation'](m,p)
    assert q>=constraint
    masks=set()
    for r in product((1,9),repeat=3):
        coords=[{(w*z*z)%q for z in range(q) if (z*z-16*t-rr)%constraint==0}
                for w,t,rr in zip(weights,res,r)]
        possible=weighted['sumsets'](coords,q)
        R=sum(w*rr for w,rr in zip(weights,r))
        masks.update(((v-R)*pow(16,-1,q))%q for v in possible)
    return Fraction(len(masks),q)


for m in range(1,9):
    eq=unweighted(m)
    for t in combinations_with_replacement(range(m),3):
        assert density([1,1,1],m,t)==Fraction(len(eq.classes(t)),eq.period)
print('all ordered patterns up to permutation, unit weights, moduli 1..8')
for w in [(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,2,2),(1,2,3)]:
    assert density(w,1,(0,0,0))==1
print('density one for all nine Sun weight triples')
for w,m,t,answer in [((1,3,9),3,(2,2,2),Fraction(13,216)),
                     ((1,3,3),3,(2,2,2),Fraction(5,72)),
                     ((1,13,169),1,(0,0,0),Fraction(139,169))]:
    actual=density(w,m,t)
    assert actual==answer
    p=3 if m==3 else 13
    hs=(4,5,6,7) if p==3 else (2,3)
    checks=[local_fraction(w,m,t,p,h) for h in hs]
    assert all(a>=actual for a in checks)
    assert all(x>=y for x,y in zip(checks,checks[1:]))
    if p==13: assert checks[-1]==actual
    print(w,m,t,'density',actual,'finite upper densities',','.join(map(str,checks)))
