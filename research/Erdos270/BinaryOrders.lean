import ModularTail
import Mathlib.Algebra.AlgebraicCard

/-! The series separates all binary choices of where a half-linear order
takes each unit step. -/
namespace Erdos270Binary
open Filter Finset Plateau270

def order (b : ℕ → Bool) (j : ℕ) : ℕ :=
  2+j/2+(if j%2=1 ∧ b (j/2)=true then 1 else 0)

@[simp] theorem order_even (b : ℕ → Bool) (k : ℕ) : order b (2*k)=k+2 := by
  simp [order,Nat.add_comm]

theorem order_odd (b : ℕ → Bool) (k : ℕ) :
    order b (2*k+1)=k+2+(if b k then 1 else 0) := by
  have h : (2*k+1)/2=k := by omega
  unfold order
  rw [h,show (2*k+1)%2=1 by omega]
  simp only [true_and, show 2+k=k+2 by omega]

theorem order_monotone (b : ℕ → Bool) : Monotone (order b) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold order
  split_ifs <;> omega

theorem order_step_le_one (b : ℕ → Bool) (n : ℕ) : order b (n+1) ≤ order b n+1 := by
  unfold order
  split_ifs <;> omega

private lemma P_left_mono (i m : ℕ) : P i m ≤ P (i+1) m := by
  induction m with
  | zero => simp [P]
  | succ m ih => rw [psucc,psucc]; exact Nat.mul_le_mul (by omega) ih

private lemma one_term_separates (i m : ℕ) (hm : 2 ≤ m) :
    term i (m+1)+tail (i+1) (m-1) < term i m := by
  have ht : 0 < (P i m:ℝ) := by exact_mod_cast ppos i m
  have hp : 2*P i m < P i (m+1) := by
    rw [psucc]; exact Nat.mul_lt_mul_of_pos_right (by omega) (ppos _ _)
  have hden : 2*P i m ≤ den (i+1) (m-1) := by
    unfold den; rw [show m-1+1=m by omega]
    exact Nat.mul_le_mul hm (P_left_mono i m)
  have h1 : term i (m+1) < (2*(P i m:ℝ))⁻¹ := by
    exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hp)
  have h2 : tail (i+1) (m-1) ≤ (2*(P i m:ℝ))⁻¹ := by
    exact inv_anti₀ (by positivity) (by exact_mod_cast hden)
  calc
    _ < (2*(P i m:ℝ))⁻¹+(2*(P i m:ℝ))⁻¹ := add_lt_add_of_lt_of_le h1 h2
    _ = term i m := by unfold term; field_simp; ring

lemma order_prefix_congr {b c : ℕ → Bool} {k : ℕ} (he : ∀ j<k, b j=c j)
    {j : ℕ} (hj : j≤2*k) : order b j=order c j := by
  unfold order
  by_cases h : j%2=1
  · rw [he _ (by omega)]
  · simp [h]

/-- First differing bit decides the strict order of the two series. -/
theorem first_difference {b c : ℕ → Bool} {k : ℕ} (he : ∀ j<k, b j=c j)
    (hb : b k=false) (hc : c k=true) : Erdos270.series (order c) < Erdos270.series (order b) := by
  let i := 2*k
  let m := k+2
  let tb := fun j => term j (order b (j+1))
  let tc := fun j => term j (order c (j+1))
  have hb0 : tb i=term i m := by dsimp [tb,i,m]; rw [order_odd,hb]; simp
  have hc0 : tc i=term i (m+1) := by dsimp [tc,i,m]; rw [order_odd,hc]; simp
  have hb1 : order b (i+1+1)=m+1 := by change order b (2*k+1+1)=_; rw [show 2*k+1+1=2*(k+1) by omega,order_even]
  have hc1 : order c (i+1+1)=m+1 := by change order c (2*k+1+1)=_; rw [show 2*k+1+1=2*(k+1) by omega,order_even]
  obtain ⟨hsb,hpb,_⟩ := Erdos270Modular.tail_bounds (order b) (order_monotone _) (n:=i+1)
    (by rw [hb1]; dsimp [m]; omega)
  obtain ⟨hsc,_,huc⟩ := Erdos270Modular.tail_bounds (order c) (order_monotone _) (n:=i+1)
    (by rw [hc1]; dsimp [m]; omega)
  have heq : (∑ j ∈ range i,tb j) = ∑ j ∈ range i,tc j := by
    apply sum_congr rfl
    intro j hj
    exact congrArg (term j) (order_prefix_congr he (by have := mem_range.mp hj; dsimp [i] at this; omega : j+1≤2*k))
  have htail : (∑' j,tc (j+(i+1))) ≤ tail (i+1) (m-1) := by
    unfold Erdos270Modular.nextDen at huc
    rw [hc1] at huc
    simpa only [tail,den,show m+1-1=m by omega,show m-1+1=m by dsimp [m]] using huc
  have hbc := hsb.sum_add_tsum_nat_add (i+1)
  have hcc := hsc.sum_add_tsum_nat_add (i+1)
  change (∑ j ∈ range (i+1),tb j) + (∑' j,tb (j+(i+1))) = _ at hbc
  change (∑ j ∈ range (i+1),tc j) + (∑' j,tc (j+(i+1))) = _ at hcc
  rw [← Erdos270Modular.series_eq (order b)] at hbc
  rw [← Erdos270Modular.series_eq (order c)] at hcc
  rw [sum_range_succ,hb0,heq] at hbc
  rw [sum_range_succ,hc0] at hcc
  have hsep := one_term_separates i m (by dsimp [m]; omega)
  change 0 < ∑' j,tb (j+(i+1)) at hpb
  linarith

theorem injective_series : Function.Injective (fun b : ℕ → Bool => Erdos270.series (order b)) := by
  classical
  intro b c hs
  by_contra h
  have hex : ∃ k, b k ≠ c k := by
    by_contra! heq
    exact h (funext heq)
  let k := Nat.find hex
  have hne : b k ≠ c k := Nat.find_spec hex
  have he (j : ℕ) (hj : j<k) : b j=c j := not_not.mp (Nat.find_min hex hj)
  cases hb : b k <;> cases hc : c k
  · exact hne (hb.trans hc.symm)
  · exact (first_difference he hb hc).ne hs.symm
  · exact (first_difference (fun j hj => (he j hj).symm) hc hb).ne hs
  · exact hne (hb.trans hc.symm)

def extend (p : ℕ → Bool) (N : ℕ) (b : ℕ → Bool) (j : ℕ) : Bool :=
  if j<N then p j else b (j-N)

private lemma extend_injective (p : ℕ → Bool) (N : ℕ) : Function.Injective (extend p N) := by
  intro b c h
  funext j
  have h' := congrFun h (j+N)
  simpa [extend] using h'

/-- For any prescribed finite prefix of bits, the set of tails giving a
rational value is at most countable. -/
theorem countable_rational_tails (p : ℕ → Bool) (N : ℕ) :
    {b : ℕ → Bool | ¬ Irrational (Erdos270.series (order (extend p N b)))}.Countable := by
  classical
  have h := (Set.countable_range ((↑) : ℚ → ℝ)).preimage
    (injective_series.comp (extend_injective p N))
  simpa only [Irrational,not_not,Function.comp_apply,Set.preimage] using h

private lemma complement_uncountable {s : Set (ℕ → Bool)} (hs : s.Countable) : ¬ sᶜ.Countable := by
  classical
  have : Uncountable (ℕ → Bool) := uncountable_iff_forall_not_surjective.mpr (by
    intro seq hs
    obtain ⟨j,hj⟩ := hs (fun n => !(seq n n))
    have h := congrFun hj j
    change seq j j = !(seq j j) at h
    cases hbit : seq j j <;> simp [hbit] at h)
  intro h
  exact Set.not_countable_univ (α := ℕ → Bool) (by simpa using hs.union h)

theorem uncountable_irrational_tails (p : ℕ → Bool) (N : ℕ) :
    ¬ {b : ℕ → Bool | Irrational (Erdos270.series (order (extend p N b)))}.Countable := by
  classical
  simpa only [Set.compl_ofPred,not_not] using complement_uncountable (countable_rational_tails p N)

theorem countable_algebraic_tails (p : ℕ → Bool) (N : ℕ) :
    {b : ℕ → Bool | IsAlgebraic ℚ (Erdos270.series (order (extend p N b)))}.Countable := by
  exact (Algebraic.countable ℚ ℝ).preimage (injective_series.comp (extend_injective p N))

theorem uncountable_transcendental_tails (p : ℕ → Bool) (N : ℕ) :
    ¬ {b : ℕ → Bool | Transcendental ℚ (Erdos270.series (order (extend p N b)))}.Countable :=
  complement_uncountable (countable_algebraic_tails p N)

#print axioms uncountable_transcendental_tails
#print axioms countable_rational_tails
#print axioms uncountable_irrational_tails
#print axioms injective_series
end Erdos270Binary
