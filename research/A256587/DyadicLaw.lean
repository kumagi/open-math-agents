import Mathlib

/-! Uniform lifting of ordered odd square floors to every fixed dyadic modulus. -/
namespace A256587DyadicLaw

theorem lift (A r u : ℤ) (k : ℕ) :
    ∃ t e : ℤ, 2*A*t^2+(2*r+1)*t-u=2^k*e := by
  induction k with
  | zero => exact ⟨0,-u,by ring⟩
  | succ k ih =>
    obtain ⟨t,e,he⟩ := ih
    refine ⟨t+2^k*e,e*(r+1+2*A*t+A*2^k*e),?_⟩
    rw [pow_succ]
    linear_combination he

theorem permutation (A r : ℤ) (k : ℕ) :
    Function.Bijective (fun t : ZMod (2^k) => 2*(A:ZMod (2^k))*t^2+(2*r+1)*t) := by
  apply (Finite.surjective_iff_bijective).mp
  intro u
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective u
  obtain ⟨t,e,he⟩ := lift A r v k
  refine ⟨(t:ZMod (2^k)),?_⟩
  have hc := congrArg (fun z : ℤ => (z:ZMod (2^k))) he
  push_cast at hc
  have hp : (2:ZMod (2^k))^k=0 := by
    exact_mod_cast (ZMod.natCast_self (2^k))
  rw [hp,zero_mul,sub_eq_zero] at hc
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat] using hc.trans hv

theorem floor_expansion (r t : ℕ) :
    (r+8*t)^2/16 = 4*t^2+r*t+r^2/16 := by
  rw [show (r+8*t)^2=r^2+(4*t^2+r*t)*16 by ring, Nat.add_mul_div_right _ _ (by decide)]
  omega

#print axioms permutation
#print axioms floor_expansion
end A256587DyadicLaw
