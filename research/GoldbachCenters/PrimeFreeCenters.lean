import ProgressionCenters

/-! Represented Goldbach centers with arbitrarily wide prime-free neighborhoods. -/

namespace GoldbachCenters

/-- In every progression, arbitrarily many consecutive composite numbers can surround a
represented center. One of its representing primes can be fixed, above any prescribed bound. -/
theorem prime_free_neighborhood (a M B P : ℕ) (hM : 0<M) :
    ∃ p : ℕ, p.Prime ∧ P<p ∧ ∀ X : ℕ, ∃ n d : ℕ, X<n ∧ n ≡ a [MOD M] ∧
      d≤n ∧ n-d=p ∧ (n+d).Prime ∧
      ∀ t : ℕ, n-B ≤ t → t ≤ n+B → ¬ t.Prime := by
  let c := a + (B+2)*M
  have hc : B+2≤c := by
    dsimp [c]
    have := Nat.le_mul_of_pos_right (B+2) hM
    omega
  let L := M*(c+B).factorial
  have hL : 0<L := Nat.mul_pos hM (Nat.factorial_pos _)
  obtain ⟨p,hp,hP,hcenters⟩ := fixed_prime_progression c L P hL
  refine ⟨p,hp,hP,?_⟩
  intro X
  obtain ⟨n,d,hn,hmod,hd,hl,hr⟩ := hcenters (X+c)
  obtain ⟨k,hk⟩ := hmod.symm.dvd'
  have hn' : n=c+L*k := by omega
  refine ⟨n,d,by omega,?_,hd,hl,hr,?_⟩
  · rw [hn']
    apply Nat.ModEq.trans (b := c)
    · exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (Nat.dvd_mul_right M _) _)
    · exact Nat.add_modEq_left_iff.mpr (Nat.dvd_mul_left M (B+2))
  · intro t ht₀ ht₁ ht
    let s := t-L*k
    have hs : 2≤s := by dsimp [s]; omega
    have hs' : s≤c+B := by dsimp [s]; omega
    have hst : t=s+L*k := by dsimp [s]; omega
    have hdiv : s ∣ L := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hs') M
    have he : s ∣ t := hst ▸ dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hdiv _)
    have heq := (Nat.dvd_prime_two_le ht hs).mp he
    omega

/-- No finite radius can capture a symmetric prime pair at all represented centers of a progression. -/
theorem all_witness_distances_large (a M B X : ℕ) (hM : 0<M) :
    ∃ n : ℕ, X<n ∧ n ≡ a [MOD M] ∧
      (∃ d : ℕ, d≤n ∧ (n-d).Prime ∧ (n+d).Prime) ∧
      ∀ d : ℕ, d≤n → (n-d).Prime → (n+d).Prime → B<d := by
  obtain ⟨p,hp,_,hall⟩ := prime_free_neighborhood a M B 0 hM
  obtain ⟨n,d,hn,hmod,hd,he,hr,hempty⟩ := hall X
  refine ⟨n,hn,hmod,⟨d,hd,he ▸ hp,hr⟩,?_⟩
  intro e _ _ hR
  by_contra! hle
  exact hempty (n+e) (by omega) (by omega) hR

end GoldbachCenters

#print axioms GoldbachCenters.prime_free_neighborhood
#print axioms GoldbachCenters.all_witness_distances_large
