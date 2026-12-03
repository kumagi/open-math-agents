"""Three-square transformations for four of Sun's weighted families."""
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from runpy import run_path
from math import lcm
import sys

base=run_path(str(Path(__file__).with_name("choose-dilations.py")))
dot, matrices=base["dot"],base["matrices"]
forms={'112':(1,1,2),'114':(1,1,4),'118':(1,1,8),'122':(1,2,2),'123':(1,2,3),'115':(1,1,5)}

def transfers(form,v):
    for a,b,c in permutations(v):
        if form=='123':
            for b1,c1 in ((b,c),(-b,c),(b,-c),(-b,-c)):
                yield (2*a+b1+c1,a-b1-c1,b1-c1)
        elif form=='115':
            for b1 in (b,-b):
                yield (a+2*b1,2*a-b1,c)
        elif form=='112':
            yield (a+b,a-b,c)
        elif form=='114' and c%2==0:
            yield (a,b,c//2)
        elif form=='118' and c%2==0:
            yield (a+b,a-b,c//2)
        elif form=='122' and (b-c)%2==0:
            yield (a,(b+c)//2,(b-c)//2)

def certify(d,form):
    weights=forms[form]
    mult={'112':2,'118':2,'115':5,'123':6}.get(form,1)
    shifts=sorted({dot(weights,lows) for lows in product((1,9),repeat=3)})
    frames=matrices(d)
    inverse=pow(d,-1,16)
    assert all(all(dot(a,b)==(d*d if i==j else 0)
                   for i,a in enumerate(zip(*m)) for j,b in enumerate(zip(*m))) for m in frames)
    lows={}
    for v in product(range(16),repeat=3):
        lows[v]={dot(weights,[t*t%16 for t in w]) for w in transfers(form,v) if all(t%2 for t in w)}
    allowed={}
    for v in product(range(16),repeat=3):
        norm=dot(v,v)%16
        offsets=[r for r in shifts if (mult*norm-r)%16==0]
        if not offsets: continue
        masks=dict.fromkeys(offsets,0)
        for i,m in enumerate(frames):
            t=tuple(inverse*dot(row,v)%16 for row in m)
            for r in lows[t]:
                if r in masks:masks[r]|=1<<i
        for r,mask in masks.items():allowed.setdefault((norm,r),set()).add(mask)
    good={key:set(range(d)) for key in allowed}
    for v in combinations_with_replacement(range(d//2+1),3):
        norm=dot(v,v)%d
        geom=sum(1<<i for i,m in enumerate(frames) if all(dot(row,v)%d==0 for row in m))
        for key,values in allowed.items():
            if norm in good[key] and any(mask&geom==0 for mask in values):
                good[key].remove(norm)
    period=mult*d
    hit={n for n in range(period) for r in shifts if (16*n+r)%mult==0
         and (m:=(16*n+r)//mult)%8 in (1,2,3,5,6)
         and m%d in good.get((m%16,r),())}
    return period,hit

cases = {'112':(1,), '114':(25,27), '115':(5,), '118':(45,),
         '122':(25,45), '123':(25,45)}


def membership(form):
    period, hit = 1, set()
    for d in cases[form]:
        mod, current = certify(d, form)
        combined = lcm(mod, period)
        hit = {n for n in range(combined) if n%mod in current or n%period in hit}
        period = combined
    return period, hit


if __name__ == '__main__':
    if sys.argv[1:] == ['--frames']:
        for form, ds in cases.items():
            for d in ds:
                frames = matrices(d)
                print(form, d, len(frames))
                for matrix in frames:
                    print(*(x for row in matrix for x in row))
    else:
        for form in cases:
            period, hit = membership(form)
            print(form, period, len(hit),
                  ''.join('1' if n in hit else '0' for n in range(period)), sep='\t')
