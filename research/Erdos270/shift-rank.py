"""Exact specialization of (theta+s/3)^(-1) J and partial fractions."""
from fractions import Fraction as Q
from math import factorial
import sys

x=Q(4,27)
def plus(a,b): return tuple(u+v for u,v in zip(a,b))
def times(c,a): return tuple(c*u for u in a)
def dot(a,b): return sum(u*v for u,v in zip(a,b))
zero=(Q(0),)*4
one,jval,tval,bone=(tuple(Q(i==k) for i in range(4)) for k in range(4))

def coefficients(limit):
    B={2:(2/x,6-2/x,-6/x,Q(0)),3:bone,4:(-Q(2,5)/x,Q(6,5)+Q(2,5)/x,-Q(6,5)/x,Q(0))}
    for s in range(5,limit+3):
        a=Q(s-3,3)
        base=(-1/(9*a),a+x,-1,0)
        B[s]=times(1/(x*(a+Q(1,2))),plus(base,times(Q(1,9)-a*a,B[s-3])))
    return B

def vectors(c,B):
    if c==0:
        F=plus(times(5,tval),times(2,jval))
        # (2k+1)(3k+1)/(3k+2)=2k+1/3+(1/3)/(3k+2)
        D=plus(plus(times(2,tval),times(Q(1,3),jval)),times(Q(1,9),B[2]))
        return F,D
    if c==1:
        return (plus(times(Q(5,3),jval),times(-Q(1,9),B[2])),
                plus(times(Q(2,3),jval),times(-Q(1,3),B[3])))
    def expansion(last, numerator):
        result=zero
        for s in range(2,last+1):
            residue=numerator(-Q(s,3))*Q((-1)**(s-2),factorial(s-2)*factorial(last-s))
            result=plus(result,times(residue/3,B[s]))
        return result
    return (expansion(c+1, lambda k: 5*k+c+2),
            expansion(c+2, lambda k: (2*k+1)*(3*k+c+1)))

def main(limit):
    B=coefficients(limit)
    bad=[]
    for c in range(limit+1):
        F,D=vectors(c,B)
        minors=[F[a]*D[b]-F[b]*D[a] for a,b in ((1,2),(1,3),(2,3))]
        if not any(minors): bad.append((c,F,D))
        if c<6: print("shift",c,"F",*[str(v) for v in F],"D",*[str(v) for v in D], "rank",2 if any(minors) else 1,flush=True)
    print("range 0..",limit,"rank failures",bad,flush=True)

if __name__=='__main__': main(int(sys.argv[1]))
