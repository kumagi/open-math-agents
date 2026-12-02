"""Propose exact Farey brackets for the order-square-root and binary-log prefixes."""
from fractions import Fraction
from math import factorial, isqrt, lcm, prod
from pathlib import Path

def bracket(L,U):
    a,b,c,d=0,1,1,0
    while True:
        A,B,C,E = L.numerator,L.denominator,U.numerator,U.denominator
        if (a+c)*B <= (b+d)*A:
            step=(b*A-a*B)//(c*B-d*A)
            assert step>=1
            a+=step*c;b+=step*d
        elif (a+c)*E > (b+d)*C:
            step=(c*E-d*C-1)//(b*C-a*E)
            assert step>=1
            c+=step*a;d+=step*b
        else:break
    assert b*c-a*d==1 and Fraction(a,b)<=L<U<Fraction(c,d)
    assert L<Fraction(a+c,b+d)<=U
    return a,b,c,d

def module(name,fn,g,n):
    D=factorial(fn(n))*lcm(*range(1,n+fn(n)+1))
    P=lambda i,k:prod(range(i+2,i+2+k))
    denominators=[P(i,fn(i+1)) for i in range(n)]
    assert all(D%v==0 for v in denominators)
    A=sum(D//v for v in denominators)
    r=fn(n+1); T=(r-1)*P(n,r-1)
    L=Fraction(A,D); U=L+Fraction(1,T)
    assert sum((Fraction(1,v) for v in denominators),Fraction())==L
    a,b,c,d=bracket(L,U)
    print(name,n,b+d,'digits',len(str(b+d)),flush=True)
    src=f"""import FareyPrefix

/-! Verified Farey denominator bound for every monotone continuation of
the specified finite prefix. Regenerate with generate-brackets.py. -/
namespace Erdos270Modular
open Finset Plateau270
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def testOrder : ℕ → ℕ := {g}

private theorem checkedD : denominator testOrder {n} = {D} := by decide +kernel

private theorem checkedA : numerator testOrder {n} = {A} := by
  unfold numerator
  rw [checkedD]
  decide +kernel

private theorem checkedT : nextDen testOrder {n} = {T} := by decide +kernel

theorem {name} (f : ℕ → ℕ) (hf : Monotone f)
    (hp : ∀ j, 1 ≤ j → j ≤ {n+1} → f j=({g}) j)
    {{q : ℕ}} {{z : ℤ}} (hq : 0<q) (hz : (q:ℝ)*Erdos270.series f=z) :
    {b+d} ≤ q := by
  obtain ⟨hD,hA,hT⟩ := prefix_congr (n:={n}) (g:=testOrder) hp (by decide)
  rw [checkedD] at hD
  rw [checkedA] at hA
  rw [checkedT] at hT
  have ho : 2 ≤ f ({n}+1) := by rw [hp _ (by decide) (by decide)]; decide +kernel
  exact denominator_of_bracket (n:={n}) (a:={a}) (b:={b}) (c:={c}) (d:={d}) hf ho
    (by decide) (by decide +kernel)
    (by rw [hD,hA]; decide +kernel) (by rw [hD,hA,hT]; decide +kernel) hq hz

#print axioms {name}
end Erdos270Modular
"""
    (Path(__file__).resolve().parent/(name+'.lean')).write_text(src)
if __name__=='__main__':
    module('SqrtPrefix256',isqrt,'Nat.sqrt',256)
    module('SqrtPrefix1024',isqrt,'Nat.sqrt',1024)
    module('LogPrefix1024',lambda n:(n+1).bit_length()-1,'fun j : ℕ => (j+1).log2',1024)
