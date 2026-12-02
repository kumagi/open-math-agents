"""Directly check dyadic fibers and compare finite median statistics."""
from collections import Counter
from math import isqrt, pi, sqrt

for k in range(15):
    m=1<<k
    fibers=Counter(((x*x)%16,(x*x//16)%m) for x in range(1,8*m,2))
    assert len(fibers)==2*m and set(fibers.values())=={2}
print('every (low remainder, dyadic summand) has exactly two roots for k=0..14')
expected=1/3+2/pi*(1-2/sqrt(3))
print('limiting mean of median/n',format(expected,'.9f'))
for n in (100000,1000000,1000003):
    maximum=isqrt(16*n+15)
    values=[u*u//16 for u in range(3,maximum+1,2)]
    lookup=set(values)
    count=odd=total=0
    for i,x in enumerate(values):
        if 3*x>n: break
        for j in range(i,len(values)):
            y=values[j]
            z=n-x-y
            if z<y: break
            if z in lookup:
                count+=1
                if y%2:
                    odd+=1
                    total+=y
    print('n',n,'total',count,'odd medians',odd,'mean odd median/n',format(total/(n*odd),'.9f'))
