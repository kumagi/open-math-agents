"""Enumerate exact exceptions to the pure three-18-gonal construction."""
from argparse import ArgumentParser
from math import isqrt


def values(bound, linear):
    limit = isqrt(bound//8+1)+2
    return sorted({8*z*z-linear*z for z in range(-limit,limit+1)
                   if 0<=8*z*z-linear*z<=bound})


def add_layer(bits, terms, mask):
    result=0
    for v in terms:
        result |= (bits << v) & mask
    return result


def absent(bits, start, end):
    missing = ((1 << (end-start+1))-1) & ~(bits >> start)
    while missing:
        bit=missing & -missing
        yield start+bit.bit_length()-1
        missing ^= bit


def run(high):
    bound=high+3
    mask=(1<<(bound+1))-1
    a=values(bound,7)
    b=values(bound,5)
    A=sum(1<<v for v in a)
    B=sum(1<<v for v in b)
    AA=add_layer(A,a,mask)
    BB=add_layer(B,b,mask)
    pure=add_layer(AA,a,mask)
    mixed=pure | (add_layer(AA,b,mask)>>1) | (add_layer(BB,a,mask)>>2) | (add_layer(BB,b,mask)>>3)
    for name, bits in [('pure',pure),('mixed',mixed)]:
        failures=list(absent(bits,0,high))
        print(f'{name} m in [0,{high}] misses {len(failures)}; largest {failures[-12:]}')
    # Directly sum the odd members of S up to a small independent check range.
    small=min(high,4096)
    odds=[v for k in range(2*isqrt(2*small+9)+3)
          if (v:=(k+1)*(k+2)//4)<=2*small+9 and v%2]
    direct={a+b+c for i,a in enumerate(odds) for j in range(i,len(odds))
            if a+2*(b:=odds[j])<=2*small+9 for c in odds[j:] if a+b+c<=2*small+9}
    assert all(bool(mixed>>m & 1)==(2*m+9 in direct) for m in range(small+1))


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("high",type=int,nargs="?",default=1048576)
    run(parser.parse_args().high)
