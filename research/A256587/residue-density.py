"""Exact natural densities of ordered floor-square residue patterns."""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod


def odd_prime_powers(m):
    n=m
    while n%2==0:
        n//=2
    p=3
    while p*p<=n:
        q=1
        e=0
        while n%p==0:
            n//=p
            q*=p
            e+=1
        if e: yield p,e,q
        p+=2
    if n>1: yield n,1,n


class Density:
    def __init__(self,m):
        if m<1: raise ValueError('positive modulus required')
        self.m=m
        self.factors=list(odd_prime_powers(m))
        self.period=m*prod(p for p,e,q in self.factors if e%2)
        self.squares={q:{i*i%q for i in range(q)} for p,e,q in self.factors}

    def classes(self,pattern):
        candidates=range(sum(pattern)%self.m,self.period,self.m)
        out=set()
        for remainders in product((1,9),repeat=3):
            coordinates=[16*t+r for t,r in zip(pattern,remainders)]
            extra=1
            for p,e,q in self.factors:
                if any(c%q not in self.squares[q] for c in coordinates): break
                if e%2 and all(c%q==0 for c in coordinates): extra*=p*q
            else:
                out.update(n for n in candidates if (16*n+sum(remainders))%extra==0)
        return out

    def test(self):
        values={u*u//16%self.period for u in range(1,8*self.period,2)}
        lifted=[{u for u in values if u%self.m==t} for t in range(self.m)]
        count=0
        for pattern in combinations_with_replacement(range(self.m),3):
            a,b,c=(lifted[t] for t in pattern)
            ab={(x+y)%self.period for x in a for y in b}
            direct={(v+z)%self.period for v in ab for z in c}
            assert direct==self.classes(pattern),(self.m,pattern)
            count+=1
        return count


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modulus',type=int,nargs='?')
    parser.add_argument('residues',type=int,nargs='*')
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if args.verify:
        for m in (1,2,3,4,5,7,8,9,12,15,18,23,25,27,45):
            system=Density(m)
            print('modulus',m,'period',system.period,'patterns checked up to permutation',system.test())
    else:
        if not args.modulus or len(args.residues)!=3:
            parser.error('supply the modulus and three ordered summand residues')
        system=Density(args.modulus)
        classes=sorted(system.classes(args.residues))
        print('period',system.period,'admissible classes',classes)
        print('natural density',Fraction(len(classes),system.period))
