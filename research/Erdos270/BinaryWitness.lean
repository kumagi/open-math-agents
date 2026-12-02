import BinaryOrders
import CompleteTest
import FareyPrefix

/-! Finite denominator exclusions in every binary cylinder. -/
namespace Erdos270Binary
open Filter Erdos270Modular

theorem order_tendsto (b : ℕ → Bool) : Tendsto (order b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  unfold order
  split_ifs <;> omega

private lemma transfer {b c : ℕ → Bool} {q n : ℕ} (hn : 0<n)
    (he : ∀ j<n+1, b j=c j) (h : certificate q (order b) n) :
    certificate q (order c) n := by
  have hs (j : ℕ) (_ : 1≤j) (hj : j≤n+1) : order b j=order c j := by
    unfold order
    rw [he _ (by omega)]
  obtain ⟨hd,ha,ht⟩ := prefix_congr hs hn
  simpa only [certificate,gap,hd,ha,ht,hs (n+1) (by omega) le_rfl] using h

/-- Each finite binary prefix can be extended so that a single integer certificate
excludes q throughout the resulting cylinder. -/
theorem extend_to_exclude (p : ℕ → Bool) (N q : ℕ) (hq : 0<q) :
    ∃ b : ℕ → Bool, ∃ length n : ℕ, N<length ∧ n<length ∧
      (∀ j<N, b j=p j) ∧
      ∀ c : ℕ → Bool, (∀ j<length, c j=b j) → certificate q (order c) n := by
  classical
  have hex : {a : ℕ → Bool | Irrational (Erdos270.series (order (extend p N a)))}.Nonempty :=
    by
      by_contra h
      exact uncountable_irrational_tails p N (by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact Set.countable_empty)
  obtain ⟨a,ha⟩ := hex
  let b := extend p N a
  have hi : Irrational (Erdos270.series (order b)) := ha
  have hqI : Irrational ((q:ℝ)*Erdos270.series (order b)) :=
    irrational_natCast_mul_iff.mpr ⟨hq.ne',hi⟩
  obtain ⟨n,hn,hc⟩ := ((eventually_gt_atTop 0).and
    (eventually_certifies (order_monotone b) (order_tendsto b) hqI.ne_int)).exists
  refine ⟨b,max N n+1,n,by omega,by omega,?_,?_⟩
  · intro j hj
    simp [b,extend,hj]
  · intro c he
    exact transfer hn (fun j hj => (he j (by omega)).symm) hc

#print axioms extend_to_exclude
end Erdos270Binary
