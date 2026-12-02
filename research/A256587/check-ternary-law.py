"""Check the mod-3 type rule, the imprimitive subtraction, and the mod-9 exception."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q

for b in product(range(3),repeat=3):
    units=set()
    for r in product((1,9),repeat=3):
        squares=[(16*t+s)%3 for t,s in zip(b,r)]
        if 2 not in squares: units.add(sum(squares))
    if b==(1,1,1): assert units=={3}
    elif b==(2,2,2): assert units=={0}
    else: assert units & {1,2}
for k in range(2,6):
    mod=3**k
    counts=Counter(x*x%mod for x in range(mod))
    all_norm=Counter()
    for (s,n),(t,m),(u,h) in product(counts.items(),repeat=3):
        all_norm[(s+t+u)%mod]+=n*m*h
    small=mod//9
    sc=Counter(x*x%small for x in range(small))
    reduced=Counter()
    for (s,n),(t,m),(u,h) in product(sc.items(),repeat=3):
        reduced[(s+t+u)%small]+=n*m*h
    for M in range(0,mod,3):
        imprimitive=27*reduced[(M//9)%small] if M%9==0 else 0
        assert Q(all_norm[M]-imprimitive,mod**2)==Q(8,9)
print('all 27 ordered patterns and primitive density 8/9 at all zero classes through 3^5')
res={((i+1)*(i+2)//4)%9 for i in range(36)}
assert {r for r in res if r%3==2}=={5}
print('attainable summand residues mod 9',sorted(res))
