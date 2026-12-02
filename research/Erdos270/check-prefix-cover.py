"""Check exact finite prefix hulls, counts, and the normalized limiting constant."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, prod


def weight(n,h): return Q(1,prod(range(n+1,n+h+1)))
def tail(n,h): return Q(1,(h-1)*prod(range(n+1,n+h)))
def mass(n,a,j):
    return Q(n*(n+1),factorial(j)*(a+j-1)*prod(range(n+j,n+j+a+1)))


count=0
for n in range(1,8):
    for a in range(2,6):
        intervals=[]
        byheight={}
        for prefix in combinations_with_replacement(range(a,11),n):
            x=sum(weight(i,h) for i,h in enumerate(prefix,1))
            h=prefix[-1]
            length=tail(n+1,h)
            intervals.append((x,x+length))
            byheight[h]=byheight.get(h,0)+length
            count+=1
        intervals.sort()
        assert all(v<w for (_,v),(w,_) in zip(intervals,intervals[1:]))
        assert all(mass(n,a,h-a)==v for h,v in byheight.items())
print('disjoint rational prefix hulls and total mass identities checked:',count)
for n in (10,100,1000,10000):
    # After multiplication by n the omitted positive tail is below 2/41!.
    approx=n*sum(mass(n,2,j) for j in range(41))
    print('n',n,'n * L(n,2)',format(float(approx),'.10f'))
for n in range(1,20):
    for H in range(4,12):
        for a in range(2,H+1):
            got=comb(n-1+H-a,H-a)*tail(n,H+1)
            want=Q(n,H*factorial(H-a)*prod(range(n+H-a,n+H+1)))
            assert got==want
print('top-height adaptive hull cancellation checked')
