"""Compute all algebraic linear relations among 1 and specified periodic sums."""
from fractions import Fraction as Q
from math import gcd,lcm
from pathlib import Path
import json
import runpy
import sys

coordinates=runpy.run_path(str(Path(__file__).with_name('periodic-decision.py')))['coordinate_vector']


def primitive(row):
    scale=lcm(*(x.denominator for x in row))
    ints=[int(x*scale) for x in row]
    factor=gcd(*ints)
    if next(x for x in reversed(ints) if x)<0: factor=-factor
    return [x//factor for x in ints]


def relations(profiles):
    for profile in profiles:
        if not profile['even'] or len(profile['even'])!=len(profile['odd']):
            raise ValueError('each profile needs two equal nonempty periods')
    p=lcm(*(len(s['even']) for s in profiles))
    dimension=1+3*p
    data=[[Q(1)]+[Q(0)]*(dimension-1)]
    for s in profiles:
        mult=p//len(s['even'])
        data.append(coordinates(s['even']*mult,s['odd']*mult))
    pivots={}
    kernel=[]
    for j,vector in enumerate(data):
        expr=[Q(i==j) for i in range(len(data))]
        for i in range(dimension):
            if not vector[i]: continue
            factor=vector[i]
            if i not in pivots:
                pivots[i]=([v/factor for v in vector],[v/factor for v in expr])
                break
            basis,coeff=pivots[i]
            vector=[v-factor*b for v,b in zip(vector,basis)]
            expr=[v-factor*b for v,b in zip(expr,coeff)]
        else:
            kernel.append(primitive(expr))
    return {'period':p,'rank':len(pivots),'relations':kernel}


if __name__=='__main__':
    profiles=json.load(sys.stdin) if len(sys.argv)==1 else json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(relations(profiles)))
