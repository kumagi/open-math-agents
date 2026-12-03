"""Two regular ternaries, exact densities and joint periodic certificates."""
from fractions import Fraction
from functools import cache
from math import gcd, lcm, isqrt
from pathlib import Path
from runpy import run_path
from sys import argv

src=Path(__file__).resolve().parent
tools=run_path(str(src/'regular-frames.py'))
scales={3:(14,20),6:(64,)}


@cache
def bad_density(offsets,e):
    """Density where every shifted integer is in the relevant Dickson exception."""
    if not offsets:return Fraction(1)
    if len(offsets)==1:return Fraction(1,8)
    total=Fraction(0)
    for z in range(9):
        if any((z+r)%9 not in (0,e) for r in offsets):continue
        rest=tuple((z+r)//9 for r in offsets if (z+r)%9==0)
        total+=bad_density(rest,e)/9
    return total


def shell_tables(k):
    rows=[]
    for d in scales[k]:
        masks=tools['scan'](k,d)
        L=lcm(16,8*d)
        rows.append((d,L,masks))
    return rows


def allowed(u,p,e):
    rem=u%p
    if rem==0:return False
    while rem%9==0:rem//=9
    return rem%9!=e


def flags(k,rows):
    base=lcm(*(L//16 for d,L,rr in rows))
    assert gcd(base,3)==1
    shifts=[tuple(sorted({r for d,L,rr in rows for r,ok in rr.items() if (16*n+r)%L in ok}))
            for n in range(base)]
    e=6 if k==3 else 3
    density=1-sum((bad_density(s,e) for s in shifts),Fraction(0))/base
    period=729*base
    bits=bytes(any(allowed(16*n+r,729,e) for r in shifts[n%base]) for n in range(period))
    return base,shifts,density,bits


def divisors(n):
    return sorted({j for d in range(1,isqrt(n)+1) if n%d==0 for j in (d,n//d)})


def intersect(parts):
    p=lcm(*(len(x) for x in parts))
    mask=int.from_bytes(parts[0]*(p//len(parts[0])),'little')
    for s in parts[1:]:mask &= int.from_bytes(s*(p//len(s)),'little')
    return mask.to_bytes(p,'little')


def joint(remaining):
    parts=list(remaining)
    for line in (src/'certified-weight-classes.tsv').read_text().splitlines():
        form,_,_,mask=line.split()
        bs=bytes(int(c) for c in mask)
        if form=='118':
            # Both possible low squares occur once 25 divides the shell and
            # its square root cannot have only split prime factors.
            mod=lcm(len(bs),25,3,7)
            def forced(w):
                return w%25==0 and (w%3!=1 or w%7 in (0,3,5,6))
            bs=bytes(bool(bs[n%len(bs)] or forced(8*n+9) or forced(8*n+41)) for n in range(mod))
        parts.append(bs)
    parts.append(bytes(int(c) for c in (src/'weight-nine-membership.txt').read_text().strip()))
    weights=intersect(parts)
    med=bytes(n in (14,55) for n in range(81))
    every=intersect([weights,med])
    p=len(weights); num=sum(weights); ten=sum(every)
    print('period',p,'all nine weights',num,'with either mod-81 median class',ten)
    # The mod-289 class is independent of these periods.
    assert gcd(p,289)==1
    extra_even=sum(weights[::2])-sum(every[::2])
    extra_odd=sum(weights[1::2])-sum(every[1::2])
    print('all ten density bound',Fraction(ten*289+extra_even+4*extra_odd,p*289))
    print('joint complete progression counts by parity',sum(every[::2]),sum(every[1::2]))
    for d in divisors(p):
        if d*ten<p:continue
        winners=[a for a in range(d) if every[a] and 0 not in every[a::d]]
        if winners:
            print('smallest divisor period contained in the mod-81 certificate',d,
                  'classes',len(winners),'first',winners[:12])
            break
    else:
        raise AssertionError('missing joint progression')
    for parity in (0,1):
        for div in divisors(p):
            if div%2 or div*ten<p:continue
            win=next((a for a in range(parity,div,2) if every[a] and 0 not in every[a::div]),None)
            if win is not None:
                print('single-parity example',parity,'residue',win,'period',div)
                break
    return d,winners


if __name__=='__main__':
    table={k:shell_tables(k) for k in scales}
    if argv[1:]==['--certificates']:
        for k,rows in table.items():
            for d,L,rr in rows:
                mats=tools['frames']((1,1,k),d)
                entries=[(r,m) for r,good in sorted(rr.items()) for m in sorted(good)]
                print(k,d,L,len(mats),len(entries))
                for mat in mats:print(*(x for row in mat for x in row))
                for r,m in entries:print(r,m)
    else:
        parts=[]
        for k,rows in table.items():
            base,rr,den,bs=flags(k,rows);parts.append(bs)
            print('weight',k,'base',base,'density',den,'period',len(bs),'classes',sum(bs),
                  'missed even residues',sum(1-b for b in bs[::2]))
        joint(parts)
