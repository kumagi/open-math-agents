import JumpBound

/-! Common denominators for the normalized Taylor coefficients of a factorial
series block with arbitrary positive rational slope. -/
namespace Erdos270PeriodicIncrements
open Nat Finset

def den (p a c d k : ℕ) :=
  ((p+a)*k+c).choose (a*k) * (((p+a)*k+c+1).ascFactorial d)

theorem normalized (p a c d k : ℕ) :
    ((a*k).factorial:ℚ)*(p*k+c).factorial/((p+a)*k+c+d).factorial =
      1/(den p a c d k:ℚ) := by
  let n := (p+a)*k+c
  have he : n=a*k+(p*k+c) := by dsimp [n]; ring
  have h := choose_mul_factorial_mul_factorial (show a*k≤n by omega)
  rw [show n-a*k=p*k+c by omega] at h
  have htotal : den p a c d k*(a*k).factorial*(p*k+c).factorial=(n+d).factorial := by
    change (n.choose (a*k)*_)*_*_ = _
    rw [← factorial_mul_ascFactorial n d,← h]
    ring
  have hp : 0<den p a c d k := by
    change 0<n.choose (a*k)*(n+1).ascFactorial d
    exact Nat.mul_pos (choose_pos (by omega)) (by positivity)
  change _/(factorial (n+d):ℚ)=_
  field_simp
  exact_mod_cast (by simpa [mul_comm,mul_left_comm,mul_assoc] using htotal :
    (a*k).factorial*(p*k+c).factorial*den p a c d k=(n+d).factorial)

theorem common_denominator {p a c d k K : ℕ} (hk : k≤K) :
    den p a c d k ∣ (lcmUpto ((p+a)*K+c+d))^(d+1) := by
  let n := (p+a)*k+c
  let top := (p+a)*K+c+d
  have hn : n+d≤top := by dsimp [n,top]; gcongr
  have h_choose : n.choose (a*k) ∣ lcmUpto top := by
    have hk' : a*k≤n := by dsimp [n]; rw [add_mul]; omega
    apply (Chebyshev.choose_dvd_lcmUpto hk').trans
    unfold lcmUpto
    apply Finset.lcm_dvd
    intro j hj
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,by
      have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have hprod (u : ℕ) (hu : u≤d) : (n+1).ascFactorial u ∣ (lcmUpto top)^u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [ascFactorial_succ,pow_succ']
      apply Nat.mul_dvd_mul _ (ih (by omega))
      change n+1+u ∣ (Icc 1 top).lcm id
      exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [pow_succ']
  exact Nat.mul_dvd_mul h_choose (hprod d (le_refl _))

#print axioms normalized
#print axioms common_denominator
end Erdos270PeriodicIncrements
