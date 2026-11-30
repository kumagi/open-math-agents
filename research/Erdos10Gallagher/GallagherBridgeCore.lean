import Mathlib

/-! From Gallagher's odd exception bound to the natural lower density. -/

namespace GallagherBridge

open Filter Finset
open scoped Topology Classical

/-- The representation set, with the definition used in Formal Conjectures. -/
abbrev sumPrimeAndTwoPows (k : ℕ) : Set ℕ :=
  {p + (pows.map (2 ^ ·)).sum | (p : ℕ) (pows : Multiset ℕ) (_ : p.Prime)
    (_ : pows.card ≤ k)}

/-- The same partial density used in Formal Conjectures for a subset of all naturals. -/
noncomputable abbrev partialDensity (S : Set ℕ) (N : ℕ) : ℝ :=
  (((S ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (Set.univ ∩ Set.Iio N).ncard

/-- The same lower density used in Formal Conjectures for a subset of all naturals. -/
noncomputable def lowerDensity (S : Set ℕ) : ℝ :=
  atTop.liminf (fun N => partialDensity S N)

theorem membership_of_exact {k n p : ℕ} (hp : p.Prime) (ν : Fin k → ℕ)
    (hn : n = p + ∑ i, 2^ν i) : n ∈ sumPrimeAndTwoPows k := by
  refine ⟨p, (List.ofFn ν : Multiset ℕ), hp, by simp, ?_⟩
  simpa [List.map_ofFn, List.sum_ofFn] using hn.symm

private theorem rep_mono {k n : ℕ} (h : n ∈ sumPrimeAndTwoPows k) :
    n ∈ sumPrimeAndTwoPows (k+1) := by
  rcases h with ⟨p, powers, hp, hk, rfl⟩
  exact ⟨p, powers, hp, hk.trans (Nat.le_add_right k 1), rfl⟩

private theorem rep_succ {k n : ℕ} (h : n ∈ sumPrimeAndTwoPows k) :
    n+1 ∈ sumPrimeAndTwoPows (k+1) := by
  rcases h with ⟨p, powers, hp, hk, rfl⟩
  refine ⟨p, 0 ::ₘ powers, hp, by simpa using Nat.succ_le_succ hk, ?_⟩
  simp only [Multiset.map_cons, Multiset.sum_cons, pow_zero]
  omega

/-- A subset of odd representatives whose successor is also covered controls the total deficit. -/
theorem card_not_mem_le (S : Set ℕ) (R : ℕ → Prop)
    (hsame : ∀ n, R n → n ∈ S) (hnext : ∀ n, R n → n+1 ∈ S)
    (N : ℕ) :
    #{n ∈ range N | n ∉ S} ≤ 1 + 2 * #{n ∈ range (N+1) | Odd n ∧ ¬ R n} := by
  classical
  let missing := (range N).filter (fun n => n ∉ S)
  let odds := missing.filter Odd
  let evens := missing.filter (fun n => ¬Odd n)
  let exc := (range (N+1)).filter (fun n => Odd n ∧ ¬ R n)
  change missing.card ≤ 1 + 2*exc.card
  have hodds : odds.card ≤ exc.card := by
    apply card_le_card
    intro n hn
    simp only [odds, missing, mem_filter, mem_range] at hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hn.2, fun hr => hn.1.2 (hsame _ hr)⟩
  have himage : ((evens.erase 0).image (fun n => n-1)) ⊆ exc := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    simp only [evens, missing, mem_erase, mem_filter, mem_range] at hn
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
    · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn.2.2
      exact ⟨k-1, by omega⟩
    · intro hr
      have h := hnext _ hr
      rw [show n-1+1 = n by omega] at h
      exact hn.2.1.2 h
  have hinj : Set.InjOn (fun n : ℕ => n-1) (evens.erase 0) := by
    intro a ha b hb he
    have ha' := ne_of_mem_erase (Finset.mem_coe.mp ha)
    have hb' := ne_of_mem_erase (Finset.mem_coe.mp hb)
    dsimp only at he
    omega
  have he1 := card_le_card himage
  rw [card_image_of_injOn hinj] at he1
  have he2 : evens.card ≤ (evens.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ evens
    · rw [card_erase_of_mem h0]
      have hc := card_pos.mpr ⟨0,h0⟩
      omega
    · simp [erase_eq_of_notMem h0]
  have hp : odds.card + evens.card = missing.card :=
    card_filter_add_card_filter_not (s := missing) (p := Odd)
  omega

private theorem partialDensity_eq (S : Set ℕ) (N : ℕ) :
    partialDensity S N = (#{n ∈ range N | n ∈ S} : ℝ) / N := by
  classical
  have hs : (↑((range N).filter (fun n => n ∈ S)) : Set ℕ) = S ∩ Set.Iio N := by
    ext n
    simp [and_comm]
  have hn : Set.Iio N = (↑(range N) : Set ℕ) := by ext n; simp
  simp only [partialDensity, Set.inter_univ, Set.univ_inter]
  rw [← hs, Set.ncard_coe_finset, hn, Set.ncard_coe_finset, card_range]

private theorem lowerDensity_of_eventual {S : Set ℕ} {r : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, r ≤ partialDensity S N) : r ≤ lowerDensity S := by
  rw [lowerDensity, Filter.liminf_eq]
  have hx : r ∈ {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ partialDensity S n} := h
  apply le_csSup _ hx
  refine ⟨1, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := hx.exists
  have hle : partialDensity S N ≤ 1 := by
    classical
    rw [partialDensity_eq]
    have hc : #{n ∈ range N | n ∈ S} ≤ N := by simpa using card_filter_le (s := range N) (p := fun n => n ∈ S)
    exact div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)
  exact hN.trans hle

/-- An eventual upper bound c times N for odd exceptions gives full natural
lower density at least one minus twice c. -/
theorem lower_density_odd_bound (k : ℕ) (R : ℕ → Prop)
    (hreps : ∀ n, R n → n ∈ sumPrimeAndTwoPows k) (c : ℝ)
    (hodd : ∀ᶠ N : ℕ in atTop,
      (#{n ∈ range (N+1) | Odd n ∧ ¬ R n} : ℝ) ≤ c*N) :
    1-2*c ≤ lowerDensity (sumPrimeAndTwoPows (k+1)) := by
  classical
  let S := sumPrimeAndTwoPows (k+1)
  by_contra! hlt
  let δ : ℝ := (1-2*c-lowerDensity S)/2
  have hδ : 0 < δ := by dsimp [δ,S]; linarith
  have hlarge : ∀ᶠ N : ℕ in atTop, 1/δ ≤ (N : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (1/δ)
  have hpartial : ∀ᶠ N : ℕ in atTop, 1-2*c-δ ≤ partialDensity S N := by
    filter_upwards [hodd, eventually_ge_atTop (1 : ℕ), hlarge] with N hc hN hδN
    have hb := card_not_mem_le S R (fun n h => rep_mono (hreps n h))
      (fun n h => rep_succ (hreps n h)) N
    have hpartition :
        #{n ∈ range N | n ∈ S} + #{n ∈ range N | n ∉ S} = N := by
      simpa using card_filter_add_card_filter_not (s := range N) (p := (· ∈ S))
    rw [partialDensity_eq]
    have hnpos : (0 : ℝ) < N := by exact_mod_cast hN
    apply (le_div_iff₀ hnpos).mpr
    have hbR : (#{n ∈ range N | n ∉ S} : ℝ) ≤
        1 + 2*(#{n ∈ range (N+1) | Odd n ∧ ¬ R n} : ℝ) := by exact_mod_cast hb
    have hpR : (#{n ∈ range N | n ∈ S} : ℝ) + (#{n ∈ range N | n ∉ S} : ℝ) = N :=
      by exact_mod_cast hpartition
    have hprod := (div_le_iff₀ hδ).mp hδN
    have hmiss : (#{n ∈ range N | n ∉ S} : ℝ) ≤ (2*c+δ) * N := by
      calc
        _ ≤ 1 + 2*(#{n ∈ range (N+1) | Odd n ∧ ¬ R n} : ℝ) := hbR
        _ ≤ 1 + 2*(c * N) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 by norm_num))
        _ ≤ _ := by nlinarith only [hprod]
    nlinarith only [hpR,hmiss]
  have hlim := lowerDensity_of_eventual hpartial
  dsimp [δ,S] at hlim
  linarith

/-- Arbitrarily small odd-exception coefficients imply Gallagher's conclusion. -/
theorem lower_density_from_odds (R : ℕ → ℕ → Prop)
    (hreps : ∀ k n, R k n → n ∈ sumPrimeAndTwoPows k)
    (hodd : ∀ δ > (0 : ℝ), ∃ k N₀ : ℕ, ∀ N ≥ N₀,
      (#{n ∈ range (N+1) | Odd n ∧ ¬ R k n} : ℝ) ≤ δ*N)
    (ε : ℝ) (hε : 0 < ε) : ∃ k, 1-ε ≤ lowerDensity (sumPrimeAndTwoPows k) := by
  obtain ⟨k,N₀,hk⟩ := hodd (ε/2) (by positivity)
  refine ⟨k+1, ?_⟩
  have h := lower_density_odd_bound k (R k) (hreps k) (ε/2)
    ((eventually_ge_atTop N₀).mono hk)
  linarith only [h]

end GallagherBridge

#print axioms GallagherBridge.lower_density_from_odds

#print axioms GallagherBridge.lower_density_odd_bound
