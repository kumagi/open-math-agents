"""Rigorous downward/upward decimal enclosures of the two positive recurrences."""
from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING
import sys

def cutoffs(max_period):
    contexts=[Context(prec=26,Emin=-999999999,Emax=999999999,rounding=r) for r in (ROUND_FLOOR,ROUND_CEILING)]
    # State (U_m, V_{m-2}, V_{m-1}, V_m).
    states=[(Decimal(1),Decimal(0),Decimal(0),Decimal(1)) for ctx in contexts]
    cuts=[1]*(max_period+1)
    for m in range(2+(5*max_period)**3):
        new=[]
        for ctx,(u,vm2,vm1,v) in zip(contexts,states):
            un=ctx.divide(ctx.add(ctx.multiply(2,u),ctx.multiply(3,vm2)),2*(m+1))
            vn=ctx.divide(ctx.add(ctx.multiply(2,v),ctx.multiply(3,un)),2*m+5)
            new.append((un,vm1,v,vn))
        for p in range(1,max_period+1):
            if m>=2+(5*p)**3: continue
            if not (states[0][0]>contexts[1].multiply(p,states[1][2]) and
                    states[0][2]>contexts[1].multiply(p,new[1][0])):
                cuts[p]=m+1
        states=new
    return cuts

if __name__=='__main__':
    for p,m in enumerate(cutoffs(int(sys.argv[1]))[1:],1):
        print(p,m)
