"""Check the squareclass obstruction without using a prime criterion to generate coverage."""
from argparse import ArgumentParser
from math import isqrt


def good_q(q):
    if q%2==0: return False
    p=3
    while p*p<=q:
        while q%p==0:
            if p%4==3: return False
            q//=p
        p+=2
    return q%4==1


def main(limit):
    cap=(16*limit+18)//25
    mask=(1<<(cap+1))-1
    roots={r:[x*x for x in range(1,isqrt(cap)+1,2) if x*x%16==r] for r in (1,9)}
    bits=sum(1<<v for v in roots[9])
    for weight,r in [(1,1),(8,9)]:
        out=0
        for v in roots[r]:
            if weight*v>cap: break
            out|=(bits<<(weight*v))&mask
        bits=out
    packed=bits.to_bytes(cap//8+1,'little')
    off=[]
    square_bad=[]
    predicted=0
    for norm in range(2,cap+1,16):
        q=isqrt(norm//2)
        missing=not ((packed[norm//8]>>(norm%8))&1)
        if 2*q*q==norm and good_q(q):
            predicted+=1
            assert missing
        if missing:
            if 2*q*q==norm: square_bad.append(q)
            else: off.append((25*norm-18)//16)
    print('X',limit,'locally admissible',len(range(2,limit+1,25)))
    print('off-square misses',len(off),'largest',max(off,default=None))
    print('squareclass misses',len(square_bad),'covered by theorem',predicted)
    print('square parameters failing beyond theorem', [q for q in square_bad if not good_q(q)][:30])


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int,nargs='?',default=2**24)
    main(parser.parse_args().limit)
