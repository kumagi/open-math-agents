import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! Symmetric prime pairs have arbitrarily large centers in every residue class. -/

namespace GoldbachCenters

open Finset

/-- Every even residue is a sum of two reduced residues modulo an arbitrary modulus. -/
theorem reduced_residues (a K : ℕ) (hK : 0<K) :
    ∃ u v : ℕ, u.Coprime K ∧ v.Coprime K ∧ u+v ≡ 2*a [MOD K] := by
  let S := K.primeFactors.filter (fun p => ¬ p ∣ a)
  let t := ∏ p ∈ S, p
  have hfilter (p : ℕ) (hp : p.Prime) (hd : p ∣ K) : p ∣ t ↔ ¬ p ∣ a := by
    constructor
    · intro ht ha
      obtain ⟨q,hq,hpq⟩ := hp.prime.exists_mem_finset_dvd ht
      obtain ⟨hKq,hqa⟩ := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primeFactors hKq
      exact hqa ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq ▸ ha)
    · intro ha
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp.mem_primeFactors hd hK.ne',ha⟩)
  have hfirst : (a+t).Coprime K := by
    by_contra h
    obtain ⟨p,hp,hs,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases ha : p ∣ a
    · exact (hfilter p hp hd).mp ((Nat.dvd_add_right ha).mp hs) ha
    · exact ha ((Nat.dvd_add_left ((hfilter p hp hd).mpr ha)).mp hs)
  have hsecond : (a+(K-1)*t).Coprime K := by
    by_contra h
    obtain ⟨p,hp,hs,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases ha : p ∣ a
    · rcases hp.dvd_mul.mp ((Nat.dvd_add_right ha).mp hs) with hk|ht
      · have hsum : p ∣ (K-1)+1 := by simpa [Nat.sub_add_cancel hK] using hd
        exact hp.not_dvd_one ((Nat.dvd_add_right hk).mp hsum)
      · exact (hfilter p hp hd).mp ht ha
    · exact ha ((Nat.dvd_add_left (dvd_mul_of_dvd_right ((hfilter p hp hd).mpr ha) _)).mp hs)
  refine ⟨a+t,a+(K-1)*t,hfirst,hsecond,?_⟩
  have hsum : a+t+(a+(K-1)*t)=2*a+K*t := by
    have he : (K-1)+1=K := Nat.sub_add_cancel hK
    nlinarith [congrArg (fun k : ℕ => k*t) he]
  rw [hsum,Nat.ModEq]
  simp

/-- One prime can be fixed while successful centers run arbitrarily far along the progression. -/
theorem fixed_prime_progression (a M B : ℕ) (hM : 0<M) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ ∀ X : ℕ, ∃ n d : ℕ, X<n ∧ n ≡ a [MOD M] ∧
      d≤n ∧ n-d=p ∧ (n+d).Prime := by
  obtain ⟨u,v,hu,hv,hs⟩ := reduced_residues a (2*M) (by positivity)
  obtain ⟨p,hpB,hp,hpu⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity) hu
  refine ⟨p,hp,hpB,?_⟩
  intro X
  obtain ⟨q,hqB,hq,hqv⟩ := Nat.forall_exists_prime_gt_and_modEq (2*X+2*a+p) (by positivity) hv
  have he : 2*a ≡ p+q [MOD 2*M] := ((hpu.add hqv).trans hs).symm
  obtain ⟨k,hk⟩ := he.dvd'
  have hsum : 2*(a+M*k)=p+q := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  let n := a+M*k
  have heq : 2*n=p+q := hsum
  refine ⟨n,n-p,by omega,?_,by omega,by omega,?_⟩
  · dsimp [n,Nat.ModEq]
    simp
  · rwa [show n+(n-p)=q by omega]

end GoldbachCenters

#print axioms GoldbachCenters.reduced_residues
#print axioms GoldbachCenters.fixed_prime_progression
