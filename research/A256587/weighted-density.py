"""Rational input density for fixed weighted ternary floor-square residues."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
import argparse


def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0: n//=p
        p=3 if p==2 else p+2
    if n>1: yield n


def valuation(n,p):
    if not n: raise ValueError('valuation at zero')
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v


def sumsets(sets,q):
    out={0}
    for choices in sets:
        out={(a+b)%q for a in out for b in choices}
    return out


@dataclass(frozen=True)
class BallUnion:
    modulus: int
    residues: frozenset

    def on_ball(self,base,modulus):
        if not self.residues: return False
        if len(self.residues)==self.modulus: return True
        if modulus>=self.modulus: return base%self.modulus in self.residues
        return None


@dataclass(frozen=True)
class ScaledPrimitive:
    p: int
    shift: int
    precision: int
    primitive: frozenset

    def unit_hit(self,v,u):
        v-=self.shift
        if v<0: return False
        q=self.p**self.precision
        if v>=self.precision and 0 in self.primitive: return True
        return any(u*self.p**j%q in self.primitive
                   for j in range(v%2,min(v,self.precision-1)+1,2))

    def on_ball(self,base,modulus):
        if base%modulus==0: return None
        v=valuation(base,self.p)
        if v<self.shift: return False
        if modulus>=self.p**(v+self.precision):
            return self.unit_hit(v,base//self.p**v)
        return None


@lru_cache(maxsize=None)
def primitive_set(p,weights):
    k=1+max(valuation(w,p) for w in weights)
    q=p**k
    all_coords=[{w*z*z%q for z in range(q)} for w in weights]
    units=[{w*z*z%q for z in range(q) if z%p} for w in weights]
    out=set()
    for i in range(3):
        out.update(sumsets([units[j] if j==i else all_coords[j] for j in range(3)],q))
    return k,frozenset(out)


def condition(p,e,weights,coords):
    q=p**e
    c=[v%q for v in coords]
    squares={z*z%q for z in range(q)}
    if any(v not in squares for v in c): return BallUnion(1,frozenset())
    zero_shift=2*((e+1)//2)
    if not any(c):
        k,prim=primitive_set(p,weights)
        if len(prim)==p**k:
            return BallUnion(p**zero_shift,frozenset({0}))
        return ScaledPrimitive(p,zero_shift,k,prim)
    precision=min(e+valuation(w,p) for w,v in zip(weights,c) if v)
    mod=p**precision
    options=[{w*v%mod} if v else {w*p**zero_shift*z*z%mod for z in range(mod)}
             for w,v in zip(weights,c)]
    return BallUnion(mod,frozenset(sumsets(options,mod)))


def mask_of(flags):
    return sum(1<<i for i,flag in enumerate(flags) if flag)


def local_masks(p,assignments):
    """Integrate simultaneous shell tests, retaining correlations of equal centers."""
    masses=defaultdict(Fraction)

    def visit(a,depth):
        mod=p**depth
        norms=[16*a+r for r,test in assignments]
        flags=[test.on_ball(n,mod) for n,(r,test) in zip(norms,assignments)]
        unresolved=[i for i,h in enumerate(flags) if h is None]
        if not unresolved:
            masses[mask_of(flags)]+=Fraction(1,mod)
            return
        r0=assignments[unresolved[0]][0]
        tests=[assignments[i][1] for i in unresolved]
        central=(16*a+r0)%mod==0 and all(assignments[i][0]==r0 for i in unresolved)
        if central and all(isinstance(t,ScaledPrimitive) and depth>=t.shift+t.precision
                           for t in tests):
            prec=max(t.precision for t in tests)
            uq=p**prec
            for v in (depth,depth+1):
                mass=Fraction(p*p,(p*p-1)*p**v*uq)
                for u in range(1,uq):
                    if u%p:
                        for i,t in zip(unresolved,tests):
                            flags[i]=t.unit_hit(v,u)
                        masses[mask_of(flags)]+=mass
            return
        for digit in range(p): visit(a+digit*mod,depth+1)

    visit(0,0)
    assert sum(masses.values())==1
    return masses


def density(weights,m,res):
    if len(weights)!=3 or min(weights)<1 or m<1 or len(res)!=3:
        raise ValueError('require three positive weights, positive modulus and three residues')
    weights=tuple(weights)
    shells=list(product((1,9),repeat=3))
    masses={255:Fraction(1)}
    for p in factors(2*m*prod(weights)):
        if p==2: continue
        e=valuation(m,p)
        assignments=[(sum(w*r for w,r in zip(weights,shell)),
                      condition(p,e,weights,[16*t+r for t,r in zip(res,shell)]))
                     for shell in shells]
        local=local_masks(p,assignments)
        merged=defaultdict(Fraction)
        for mask,mass in masses.items():
            for fine,pmass in local.items(): merged[mask&fine]+=mass*pmass
        masses=merged
    dyadic=2**(valuation(m,2)+min(valuation(w,2) for w in weights))
    return sum(value for mask,value in masses.items() if mask)/dyadic


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('weights',type=int,nargs=3)
    parser.add_argument('modulus',type=int)
    parser.add_argument('residues',type=int,nargs=3)
    args=parser.parse_args()
    print(density(args.weights,args.modulus,args.residues))
