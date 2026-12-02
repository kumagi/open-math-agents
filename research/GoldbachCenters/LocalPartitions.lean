import PrescribedPrime

namespace GoldbachCenters

/-- Every bounded Goldbach summand in a whole interval of centers must use the
same large partner. The remaining candidate in each cell is completely explicit.
The interval is indexed by h to cover positions on both sides of its midpoint n. -/
theorem local_partitions {p M a v : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hv : v.Coprime (2*M)) (hres : p+v ≡ 2*a [MOD 2*M]) (J T B X : ℕ) :
    ∃ n q : ℕ, X<n ∧ J<n ∧ T<q ∧ n ≡ a [MOD M] ∧ q.Prime ∧ p+q=2*n ∧
      (∀ z, n-B≤z → z≤n+B → ¬z.Prime) ∧
      ∀ h≤2*J, ∀ r≤T, (2*(n-J+h)-r).Prime ↔ r+2*J=p+2*h := by
  let R := B+2*J+T+p+1
  obtain ⟨n,hn,ha,_,hpn,hq,_,hfree,hiso⟩ :=
    prescribed_least_prime hp hM hv hres R (X+R+1)
  let q := 2*n-p
  have he : p+q=2*n := by dsimp [q]; omega
  refine ⟨n,q,by omega,by dsimp [R] at hn; omega,by dsimp [q,R] at *; omega,ha,hq,he,?_,?_⟩
  · intro z hz hz'
    apply hfree <;> dsimp [R] at * <;> omega
  · intro h hh r hr
    let y := 2*(n-J+h)-r
    have hn' : R<n := by omega
    have hnJ : J≤n := by dsimp [R] at hn'; omega
    have hnr : r≤2*(n-J+h) := by dsimp [R] at hn'; omega
    have heq : y+2*J+r=q+p+2*h := by dsimp [y]; omega
    change y.Prime ↔ _
    constructor
    · intro hy
      by_cases hsame : y=q
      · omega
      rcases lt_or_gt_of_ne hsame with hl|hg
      · have hj : 0<q-y := by omega
        have hb : q-y≤R := by dsimp [R]; omega
        have hnpr := (hiso (q-y) hj hb).1
        change ¬(q-(q-y)).Prime at hnpr
        exact False.elim (hnpr (by rwa [show q-(q-y)=y by omega]))
      · have hj : 0<y-q := by omega
        have hb : y-q≤R := by dsimp [R]; omega
        have hnpr := (hiso (y-q) hj hb).2
        change ¬(q+(y-q)).Prime at hnpr
        exact False.elim (hnpr (by rwa [show q+(y-q)=y by omega]))
    · intro h
      rwa [show y=q by omega]

/-- Arbitrarily long intervals in every center progression have no Goldbach
representation using a summand at most T at any position. Their middle even
number has a prime-pair representation, and its center can be prime-free. -/
theorem represented_in_small_summand_desert (a M J T B : ℕ) (hM : 0<M) :
    ∃ p : ℕ, p.Prime ∧ T+2*J<p ∧ ∀ X : ℕ, ∃ n q : ℕ,
      X<n ∧ J<n ∧ n ≡ a [MOD M] ∧ q.Prime ∧ p+q=2*n ∧
      (∀ z, n-B≤z → z≤n+B → ¬z.Prime) ∧
      ∀ h≤2*J, ∀ r≤T, ¬(2*(n-J+h)-r).Prime := by
  obtain ⟨u,v,hu,hv,hs⟩ := reduced_residues a (2*M) (by positivity)
  obtain ⟨p,hpT,hp,hpu⟩ := Nat.forall_exists_prime_gt_and_modEq (T+2*J) (by positivity) hu
  have hres := (hpu.add (Nat.ModEq.refl v)).trans hs
  refine ⟨p,hp,hpT,fun X => ?_⟩
  obtain ⟨n,q,hn,hnJ,_,ha,hq,he,hfree,hparts⟩ :=
    local_partitions hp hM hv hres J T B X
  exact ⟨n,q,hn,hnJ,ha,hq,he,hfree,fun h hh r hr hpr => by
    have := (hparts h hh r hr).mp hpr
    omega⟩

/-- A prime summand p whose partner is prime, with no smaller prime summand. -/
def LeastSummand (N p : ℕ) : Prop :=
  p.Prime ∧ p≤N ∧ (N-p).Prime ∧ ∀ r<p, r.Prime → ¬(N-r).Prime

private theorem least_of_local {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p+q=N) (h : ∀ r<p, ¬(N-r).Prime) : LeastSummand N p :=
  ⟨hp,by omega,by rwa [show N-p=q by omega], fun r hr _ => h r hr⟩

/-- Every given twin-prime pair occurs as the two least Goldbach summands at
consecutive even numbers, infinitely often and with a common prime partner. -/
theorem twin_least_summands {p : ℕ} (hp : p.Prime) (ht : (p+2).Prime) (X : ℕ) :
    ∃ n q : ℕ, X<n ∧ q.Prime ∧ p+q=2*n ∧
      LeastSummand (2*n) p ∧ LeastSummand (2*n+2) (p+2) := by
  have hp2 : p≠2 := by rintro rfl; norm_num at ht
  have ho := hp.eq_two_or_odd.resolve_left hp2
  have hres : p+1 ≡ 2*0 [MOD 2*1] := by change (p+1)%2=0; omega
  obtain ⟨n,q,hn,hnJ,_,_,hq,he,_,h⟩ :=
    local_partitions hp (M:=1) (a:=0) (v:=1) (by decide) (by decide) hres 1 (p+2) 0 X
  refine ⟨n,q,hn,hq,he,least_of_local hp hq he ?_,
    least_of_local ht hq (by omega : p+2+q=2*n+2) ?_⟩
  · intro r hr ha
    have h1 := h 1 (by decide) r (by omega)
    rw [show 2*(n-1+1)=2*n by omega] at h1
    have := h1.mp ha
    omega
  · intro r hr ha
    have h2 := h 2 (by decide) r (by omega)
    rw [show 2*(n-1+2)=2*n+2 by omega] at h2
    have := h2.mp ha
    omega

/-- Three consecutive least summands 3, 5 and 7 occur infinitely often. -/
theorem three_five_seven (X : ℕ) : ∃ m q : ℕ, X<m ∧ q.Prime ∧ 3+q=2*m ∧
    LeastSummand (2*m) 3 ∧ LeastSummand (2*m+2) 5 ∧ LeastSummand (2*m+4) 7 := by
  obtain ⟨n,q,hn,hnJ,_,_,hq,he,_,h⟩ :=
    local_partitions (p:=5) (M:=1) (a:=0) (v:=1) (by decide) (by decide) (by decide)
      (by decide) 1 7 0 (X+1)
  let m := n-1
  have hmn : m+1=n := by dsimp [m]; omega
  refine ⟨m,q,by omega,hq,by omega,
    least_of_local (by decide : Nat.Prime 3) hq (by omega : 3+q=2*m) ?_,
    least_of_local (by decide : Nat.Prime 5) hq (by omega : 5+q=2*m+2) ?_,
    least_of_local (by decide : Nat.Prime 7) hq (by omega : 7+q=2*m+4) ?_⟩
  · intro r hr hh
    have h0 := h 0 (by decide) r (by omega)
    rw [show 2*(n-1+0)=2*m by omega] at h0
    have := h0.mp hh
    omega
  · intro r hr hh
    have h1 := h 1 (by decide) r (by omega)
    rw [show 2*(n-1+1)=2*m+2 by omega] at h1
    have := h1.mp hh
    omega
  · intro r hr hh
    have h2 := h 2 (by decide) r (by omega)
    rw [show 2*(n-1+2)=2*m+4 by omega] at h2
    have := h2.mp hh
    omega

end GoldbachCenters

#print axioms GoldbachCenters.local_partitions
#print axioms GoldbachCenters.represented_in_small_summand_desert

#print axioms GoldbachCenters.twin_least_summands
#print axioms GoldbachCenters.three_five_seven
