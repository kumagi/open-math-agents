import FormalConjectures.ErdosProblems.«654»

/-! Counting repeated pinned distances by ordered isosceles triples. -/

namespace Erdos654CollisionCounting

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Ordered pairs of different inputs with the same value. -/
def collisionPairs (s : Finset α) (f : α → β) : Finset (α × α) :=
  (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)

private lemma collision_fiber_card (s : Finset α) (f : α → β) (y : β) :
    #{p ∈ collisionPairs s f | f p.1 = y} =
      #{x ∈ s | f x = y} * (#{x ∈ s | f x = y} - 1) := by
  let t := s.filter (fun x => f x = y)
  let pairs := (collisionPairs s f).filter (fun p => f p.1 = y)
  change pairs.card = t.card * (t.card - 1)
  have hmaps : (pairs : Set (α × α)).MapsTo Prod.fst t := by
    intro p hp
    have hp' : p ∈ pairs := hp
    simp only [pairs, collisionPairs, mem_filter, mem_product] at hp'
    exact mem_filter.mpr ⟨hp'.1.1.1, hp'.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    _ = ∑ _x ∈ t, (t.card - 1) := by
      apply sum_congr rfl
      intro x hx
      have hx' : x ∈ s ∧ f x = y := mem_filter.mp hx
      have he : {p ∈ pairs | p.1 = x} = ((t.erase x).image (Prod.mk x)) := by
        ext p
        rcases p with ⟨a,b⟩
        by_cases ha : a = x
        · subst a
          simp only [pairs, collisionPairs, t, mem_filter, mem_product, mem_image, mem_erase,
            Prod.mk.injEq, true_and, and_true, and_assoc]
          grind
        · simp only [pairs, collisionPairs, t, mem_filter, mem_product, mem_image, mem_erase,
            Prod.mk.injEq, ha, and_false]
          grind
      rw [he]
      calc
        _ = (t.erase x).card := card_image_of_injOn
          (by intro a _ b _ h; exact (Prod.mk.inj h).2)
        _ = _ := card_erase_of_mem hx
    _ = _ := by simp

/-- The ordered collision count controls twice the deficit of the image size. -/
theorem twice_card_le (s : Finset α) (f : α → β) :
    2 * s.card ≤ 2 * (s.image f).card + (collisionPairs s f).card := by
  have hmaps : (collisionPairs s f : Set (α × α)).MapsTo
      (fun p => f p.1) (s.image f) := by
    intro p hp
    have hp' : p ∈ collisionPairs s f := hp
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp').1).1
  have h (k : ℕ) : 2*k ≤ 2+k*(k-1) := by
    by_cases hk : 2 ≤ k
    · have hmul := Nat.mul_le_mul_right (k-1) hk
      omega
    · have hsmall : k = 0 ∨ k = 1 := by omega
      rcases hsmall with rfl | rfl <;> decide
  calc
    2 * s.card = ∑ y ∈ s.image f, 2 * #{x ∈ s | f x = y} := by
      nth_rewrite 1 [card_eq_sum_card_image f s]
      rw [mul_sum]
    _ ≤ ∑ y ∈ s.image f, (2 + #{x ∈ s | f x = y} * (#{x ∈ s | f x = y} - 1)) := by
      exact sum_le_sum (fun y _ => h _)
    _ = 2 * (s.image f).card + (collisionPairs s f).card := by
      rw [sum_add_distrib, card_eq_sum_card_fiberwise hmaps]
      congr 1
      · simp [Nat.mul_comm]
      · exact sum_congr rfl (fun y _ => (collision_fiber_card s f y).symm)

/-- Under the three-point fiber cap, ordered collisions are at most three times the deficit. -/
theorem card_collisions_add_three_image_le (s : Finset α) (f : α → β)
    (hcap : ∀ y ∈ s.image f, #{x ∈ s | f x = y} ≤ 3) :
    (collisionPairs s f).card + 3 * (s.image f).card ≤ 3 * s.card := by
  have hmaps : (collisionPairs s f : Set (α × α)).MapsTo
      (fun p => f p.1) (s.image f) := by
    intro p hp
    have hp' : p ∈ collisionPairs s f := hp
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp').1).1
  rw [card_eq_sum_card_fiberwise hmaps, card_eq_sum_card_image f s, mul_sum]
  have hconst : ∑ _y ∈ s.image f, (3 : ℕ) = 3 * (s.image f).card := by
    simp [Nat.mul_comm]
  rw [← hconst, ← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [collision_fiber_card]
  set k := #{x ∈ s | f x = y} with hk
  have hpos : 0 < k := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  have hsmall : k ≤ 3 := hcap y hy
  have he : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases he with he | he | he <;> rw [he] <;> decide

variable {X : Type*} [MetricSpace X]

/-- The number of ordered pairs of other points at equal distance from a pin. -/
noncomputable def pinnedCollisionCount (s : Finset X) (t : X) : ℕ := by
  classical
  exact (collisionPairs (s.erase t) (fun x => dist x t)).card

/-- Twice the pinned distance deficit is at most the number of ordered collisions. -/
theorem pinned_twice_card_le (s : Finset X) {t : X} (ht : t ∈ s) :
    2 * (s.card - 1) ≤ 2 * distinctDistancesFrom s t + pinnedCollisionCount s t := by
  classical
  have h := twice_card_le (s.erase t) (fun x => dist x t)
  rw [card_erase_of_mem ht] at h
  unfold distinctDistancesFrom pinnedCollisionCount
  convert h using 4

/-- A total bound on ordered collisions supplies a pin with a small distance deficit. -/
theorem exists_pin_of_collision_bound (s : Finset X) (hs : s.Nonempty) (K : ℕ)
    (h : (∑ t ∈ s, pinnedCollisionCount s t) ≤ s.card * K) :
    ∃ t ∈ s, 2 * (s.card - 1) ≤ 2 * distinctDistancesFrom s t + K := by
  obtain ⟨t, ht, hmin⟩ := exists_min_image s (pinnedCollisionCount s) hs
  have hmin' : s.card * pinnedCollisionCount s t ≤ s.card * K := by
    calc
      _ = ∑ _x ∈ s, pinnedCollisionCount s t := by simp
      _ ≤ ∑ x ∈ s, pinnedCollisionCount s x := sum_le_sum hmin
      _ ≤ _ := h
  have hpin := Nat.le_of_mul_le_mul_left hmin' (card_pos.mpr hs)
  exact ⟨t, ht, (pinned_twice_card_le s ht).trans (Nat.add_le_add_left hpin _)⟩


open EuclideanGeometry

/-- The no-four-concyclic condition makes the distance deficit and collision count comparable. -/
theorem pinned_collisions_add_three_distances_le
    (s : Finset (EuclideanSpace ℝ (Fin 2))) (hs : NoFourConcyclic s)
    {t : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ s) :
    pinnedCollisionCount s t + 3 * distinctDistancesFrom s t ≤ 3 * (s.card - 1) := by
  classical
  have hcap (r : ℝ) (_ : r ∈ (s.erase t).image (fun x => dist x t)) :
      #{x ∈ s.erase t | dist x t = r} ≤ 3 := by
    by_contra! h
    obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq h
    refine hs (T : Set (EuclideanSpace ℝ (Fin 2))) (fun x hx => ?_)
      (by rw [Set.ncard_coe_finset, hT4])
      ⟨t, r, fun x hx => (Finset.mem_filter.mp (hT (Finset.mem_coe.mp hx))).2⟩
    exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hT (Finset.mem_coe.mp hx))).1
  have h := card_collisions_add_three_image_le (s.erase t) (fun x => dist x t) hcap
  rw [card_erase_of_mem ht] at h
  unfold distinctDistancesFrom pinnedCollisionCount
  convert h using 4
  · ext x
    simp
  · ext d
    simp

open Filter

/-- The near-one claim is equivalent to finding a pin with sublinear collision count. -/
theorem near_one_iff_collision :
    (type_of% @Erdos654.erdos_654.variants.general_position_one_sub_eps) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n → InGeneralPosition s →
          ∃ t ∈ s, (pinnedCollisionCount s t : ℝ) < ε * n := by
  constructor
  · intro h ε hε
    filter_upwards [h (ε/3) (by positivity)] with n hn
    intro s hs hgp
    obtain ⟨t, ht, hd⟩ := hn s hs hgp
    refine ⟨t, ht, ?_⟩
    have hc := pinned_collisions_add_three_distances_le s hgp.2 ht
    have hcR : (pinnedCollisionCount s t : ℝ) + 3 * distinctDistancesFrom s t ≤
        3 * ((s.card - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    have hsub : ((s.card - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show s.card - 1 ≤ n by omega)
    nlinarith only [hcR, hsub, hd]
  · intro h ε hε
    have hlarge : ∀ᶠ n : ℕ in atTop, 2/ε ≤ (n : ℝ) :=
      (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (2/ε)
    filter_upwards [h ε hε, hlarge] with n hn hnlarge
    intro s hs hgp
    obtain ⟨t, ht, hc⟩ := hn s hs hgp
    refine ⟨t, ht, ?_⟩
    have hcR : 2 * ((s.card - 1 : ℕ) : ℝ) ≤
        2 * distinctDistancesFrom s t + pinnedCollisionCount s t := by
      exact_mod_cast pinned_twice_card_le s ht
    have hpos : 1 ≤ s.card := card_pos.mpr ⟨t,ht⟩
    rw [Nat.cast_sub hpos, Nat.cast_one, hs] at hcR
    have hl := (div_le_iff₀ hε).mp hnlarge
    nlinarith only [hc, hcR, hl]

end Erdos654CollisionCounting

#print axioms Erdos654CollisionCounting.pinned_twice_card_le
#print axioms Erdos654CollisionCounting.exists_pin_of_collision_bound

#print axioms Erdos654CollisionCounting.pinned_collisions_add_three_distances_le

#print axioms Erdos654CollisionCounting.near_one_iff_collision
