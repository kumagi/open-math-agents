import EmbeddedKernel
import BlockCounts

namespace A361190

open Finset
open scoped BigOperators

/-- The up/left word realizing one specified embedded transition. -/
def BlockWords (x y : Site) : Type :=
  if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
    let u := y.1+1-x.1
    let l := x.2+2-y.2
    {w : Fin (u+l) → Bool // (List.ofFn w).count true = u}
  else Empty

instance (x y : Site) : Finite (BlockWords x y) := by
  unfold BlockWords
  split <;> infer_instance

theorem block_card (x y : Site) (h : x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2) :
    Nat.card (BlockWords x y) =
      ((y.1+1-x.1)+(x.2+2-y.2)).choose (y.1+1-x.1) := by
  rw [BlockWords, if_pos h, Nat.card_eq_fintype_card]
  let u := y.1+1-x.1
  let l := x.2+2-y.2
  let words : Finset (Fin (u+l) → Bool) := univ.filter (fun w => (List.ofFn w).count true = u)
  have hc : Fintype.card {w : Fin (u+l) → Bool // (List.ofFn w).count true = u} = words.card :=
    Fintype.card_ofFinset words (fun w => by
      change w ∈ words ↔ (List.ofFn w).count true = u
      simp [words])
  exact hc.trans (card_binary_words _ _)

/-- Finite type of embedded paths with their intervening words distinguished. -/
def PathWords : ℕ → Site → Site → Type
  | 0, x, y => if x = y then PUnit else Empty
  | n+1, x, y =>
    (z : ↥(box (y.1+n+1) (x.2+3))) × (BlockWords x z × PathWords n z y)

instance path_words_finite (n : ℕ) (x y : Site) : Finite (PathWords n x y) := by
  induction n generalizing x y with
  | zero =>
    unfold PathWords
    split <;> infer_instance
  | succ n ih =>
    rw [PathWords]
    let (z : Site) : Finite (PathWords n z y) := ih z y
    infer_instance

theorem path_card_succ (n : ℕ) (x y : Site) :
    Nat.card (PathWords (n+1) x y) =
      ∑ z ∈ box (y.1+n+1) (x.2+3), Nat.card (BlockWords x z) * Nat.card (PathWords n z y) := by
  rw [PathWords, Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Finset.sum_attach _ (fun z : Site =>
    Nat.card (BlockWords x z) * Nat.card (PathWords n z y))

noncomputable def monomial (n : ℕ) (x y : Site) : ℝ :=
  (4 : ℝ)^((x.1 : ℤ)-y.1-2*(n : ℤ)) * (2 : ℝ)^((y.2 : ℤ)-x.2-2*(n : ℤ))

theorem monomial_mul (n m : ℕ) (x y z : Site) :
    monomial n x y * monomial m y z = monomial (n+m) x z := by
  unfold monomial
  rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  push_cast
  congr 2 <;> ring

theorem stepWeight_card (x y : Site) :
    stepWeight x y = Nat.card (BlockWords x y) * monomial 1 x y := by
  by_cases h : x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2
  · let u := y.1+1-x.1
    let l := x.2+2-y.2
    have h4 : (x.1 : ℤ)-y.1-2 = -(u+1 : ℤ) := by
      dsimp [u]
      omega
    have h2 : (y.2 : ℤ)-x.2-2 = -(l : ℤ) := by
      dsimp [l]
      omega
    rw [stepWeight, if_pos h, block_card x y h]
    change ((u+l).choose u : ℝ) / (4:ℝ)^(u+1) / (2:ℝ)^l = _
    unfold monomial
    norm_num only [Nat.cast_one, mul_one]
    rw [h4, h2, zpow_neg, zpow_neg]
    have hpow : (4:ℝ)^((u : ℤ)+1) = (4:ℝ)^(u+1 : ℕ) := by
      exact_mod_cast (zpow_natCast (4:ℝ) (u+1))
    rw [hpow, zpow_natCast]
    simp [div_eq_mul_inv, mul_assoc, u, l]
  · simp [stepWeight, BlockWords, h]

theorem kernel_card (n : ℕ) (x y : Site) :
    kernel n x y = Nat.card (PathWords n x y) * monomial n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [kernel, PathWords, monomial]
    · simp [kernel, PathWords, h]
  | succ n ih =>
    rw [kernel, path_card_succ, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [stepWeight_card, ih, Nat.cast_mul, mul_mul_mul_comm, monomial_mul, Nat.add_comm 1 n]

/-- Entrance and exit weights telescope with each path's intermediate
word weights to the single weight of a complete excursion. -/
theorem telescope (n r s : ℕ) :
    (1/(4:ℝ)^(r+2)) * kernel n (r,0) (0,s) * (1/(2:ℝ)^(s+2)) =
      (Nat.card (PathWords n (r,0) (0,s)) : ℝ) / (2:ℝ)^(6*(n+1)) := by
  rw [kernel_card, monomial]
  simp only [Nat.cast_zero, sub_zero]
  simp only [← zpow_natCast, ← zpow_neg, div_eq_mul_inv]
  have h4 : ∀ a : ℤ, (4:ℝ)^a = (2:ℝ)^(2*a) := by
    intro a
    rw [show (4:ℝ) = (2:ℝ)^((2:ℕ):ℤ) by norm_num, ← zpow_mul]
    rfl
  simp_rw [h4]
  calc
    _ = (Nat.card (PathWords n (r,0) (0,s)) : ℝ) *
        (((2:ℝ)^(2 * (-((r+2 : ℕ) : ℤ)))) *
        ((2:ℝ)^(2*((r : ℤ)-2*(n : ℤ)))) *
        ((2:ℝ)^((s : ℤ)-2*(n : ℤ))) *
        ((2:ℝ)^(-((s+2 : ℕ) : ℤ)))) := by ring
    _ = _ := by
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      push_cast
      congr 2
      ring

end A361190

#print axioms A361190.kernel_card
#print axioms A361190.telescope
