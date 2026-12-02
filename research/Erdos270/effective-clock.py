"""Exact staircase clock and an effective full-dimension mass threshold."""
import argparse
from fractions import Fraction as Q

START=4096


def clock(q):
    if q<1: raise ValueError("positive index required")
    k=q.bit_length()-1
    return q**(2*k+1) >> (k*(k+1))


def width(q):
    return (clock(q+1)-clock(q))//2


def mass_threshold(s):
    if not 0<s<1: raise ValueError("choose 0<s<1")
    k=0
    while Q(1,2**k)>(1-s)/8:
        k+=1
    delta=Q(1,2**k)
    def polynomial(t):
        return (1-delta)*((t-k)**2-t-1)-s*((1+delta)*((t+1)**2+3)+2*delta)
    def derivative(t):
        return (1-delta)*(2*(t-k)-1)-2*s*(1+delta)*(t+1)
    t=k+12
    while polynomial(t)<0 or derivative(t)<0:
        t*=2
    return t


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exponent',type=Q,default=Q(9,10))
    args=parser.parse_args()
    for q in (START,START+1,2*START-1,2*START,4*START,8*START):
        k=q.bit_length()-1
        assert width(q)+1>=clock(q)//q
        assert 16*width(q)<=clock(q)
        print('block',q,'clock bits',clock(q).bit_length(),'width bits',width(q).bit_length())
    print('exponent',args.exponent,'sufficient log2(block)',mass_threshold(args.exponent))
