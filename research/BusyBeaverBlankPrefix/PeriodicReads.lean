import BlankReads

/-! Reducing an infinite no-revisit condition to tests on one preperiod and one period. -/

namespace BlankPrefix

structure PeriodicBlankTrace {M : FiveMachine} (t : BlankTrace M) where
  preperiod : ℕ
  period : ℕ
  period_pos : 0 < period
  drift : ℤ
  position_at : ∀ (k r : ℕ), r < period →
    t.position (preperiod+k*period+r)=t.position (preperiod+r)+(k:ℤ)*drift
  symbol_at : ∀ (k r : ℕ), r < period →
    t.symbol (preperiod+k*period+r)=t.symbol (preperiod+r)

/-- Equality is ruled out for every nonnegative permitted shift of the cycle. -/
theorem periodicBlankTrace_nonhalting {M : FiveMachine} (t : BlankTrace M)
    (u : PeriodicBlankTrace t)
    (hprefix : ∀ i j, i < j → j < u.preperiod → t.symbol i=1 → t.position i≠t.position j)
    (hcross : ∀ (i r k : ℕ), i < u.preperiod → r < u.period → t.symbol i=1 →
      t.position i≠t.position (u.preperiod+r)+(k:ℤ)*u.drift)
    (hcycle : ∀ (r s k : ℕ), r < u.period → s < u.period → (0 < k ∨ r < s) →
      t.symbol (u.preperiod+r)=1 →
      t.position (u.preperiod+r)≠t.position (u.preperiod+s)+(k:ℤ)*u.drift) :
    ¬ M.IsHalting := by
  apply blankTrace_nonhalting t
  intro i j hij hmark heq
  have split (n : ℕ) (hn : u.preperiod ≤ n) :
      ∃ k r, r < u.period ∧ n=u.preperiod+k*u.period+r := by
    refine ⟨(n-u.preperiod)/u.period,(n-u.preperiod)%u.period,
      Nat.mod_lt _ u.period_pos,?_⟩
    have hd := Nat.mod_add_div (n-u.preperiod) u.period
    rw [Nat.mul_comm u.period] at hd
    omega
  by_cases hj : j < u.preperiod
  · exact hprefix i j hij hj hmark heq
  obtain ⟨l,s,hs,rfl⟩ := split j (by omega)
  rw [u.position_at l s hs] at heq
  by_cases hi : i < u.preperiod
  · exact hcross i s l hi hs hmark heq
  obtain ⟨k,r,hr,rfl⟩ := split i (by omega)
  rw [u.position_at k r hr] at heq
  rw [u.symbol_at k r hr] at hmark
  have hkl : k ≤ l := by
    by_contra! hlk
    have hmul := Nat.mul_le_mul_right u.period (show l+1 ≤ k by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega
  have hshift : 0 < l-k ∨ r < s := by
    by_cases hek : l=k
    · right
      rw [hek] at hij
      omega
    · left
      omega
  apply hcycle r s (l-k) hr hs hshift hmark
  rw [Nat.cast_sub hkl]
  linarith

end BlankPrefix

#print axioms BlankPrefix.periodicBlankTrace_nonhalting
