import Mathlib

/-!
# Coloring the signed open-boundary TASEP

These are the updates in Mandelshtam–Valencia-Porras, arXiv:2607.24637,
Definition 2.6. The two boundary clocks can have independent rates.
-/

namespace OpenTasep

open Finset

abbrev Word (n : ℕ) := Fin (n + 1) → ℤ

/-- The two boundary clocks and the n bulk clocks on n+1 sites. -/
abbrev Clock (n : ℕ) := Bool ⊕ Fin n

def update {n : ℕ} (clock : Clock n) (s : Word n) : Word n :=
  match clock with
  | .inl false => Function.update s 0 (max (s 0) (-(s 0)))
  | .inl true => Function.update s (Fin.last n) (min (s (Fin.last n)) (-(s (Fin.last n))))
  | .inr i =>
    let a := s i.castSucc
    let b := s i.succ
    Function.update (Function.update s i.castSucc (min a b)) i.succ (max a b)

def colorWord {n : ℕ} (f : ℤ → ℤ) (s : Word n) : Word n :=
  f ∘ s

private theorem color_update_at {α : Type*} [DecidableEq α]
    (f : ℤ → ℤ) (s : α → ℤ) (i : α) (a : ℤ) :
    f ∘ Function.update s i a = Function.update (f ∘ s) i (f a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

/-- Each clock, including its self-loops, commutes with a monotone odd coloring. -/
theorem update_color {n : ℕ} {f : ℤ → ℤ} (hmono : Monotone f)
    (hodd : ∀ z, f (-z) = -f z) (clock : Clock n) (s : Word n) :
    colorWord f (update clock s) = update clock (colorWord f s) := by
  rcases clock with (_ | _) | i
  · simp [colorWord, update, color_update_at, hmono.map_max, hodd]
  · simp [colorWord, update, color_update_at, hmono.map_min, hodd]
  · simp [colorWord, update, color_update_at, hmono.map_min, hmono.map_max]

/-- Commutation with the elementary clocks on all signed words characterizes
coordinatewise colorings. The two-site case suffices for the necessity. -/
theorem characterize_colorings (f : ℤ → ℤ) :
    (∀ (n : ℕ) (clock : Clock n) (s : Word n),
      colorWord f (update clock s) = update clock (colorWord f s)) ↔
      Monotone f ∧ (∀ z, f (-z) = -f z) := by
  constructor
  · intro h
    constructor
    · intro a b hab
      let s : Word 1 := ![a, b]
      have h0 := congrFun (h 1 (.inr 0) s) 0
      have hmin : f a = min (f a) (f b) := by
        simpa [colorWord, update, s, min_eq_left hab] using h0
      exact hmin.le.trans (min_le_right _ _)
    · have nonneg_case (z : ℤ) (hz : 0 ≤ z) : f (-z) = -f z := by
        let s : Word 1 := fun _ => z
        have left := congrFun (h 1 (.inl false) s) 0
        have hmax : f z = max (f z) (-f z) := by
          simpa [colorWord, update, s, max_eq_left (show -z ≤ z by omega)] using left
        have hle : -(f z) ≤ f z := (le_max_right _ _).trans_eq hmax.symm
        have right := congrFun (h 1 (.inl true) s) (Fin.last 1)
        simpa [colorWord, update, s, min_eq_right (show -z ≤ z by omega),
          min_eq_right hle] using right
      intro z
      by_cases hz : 0 ≤ z
      · exact nonneg_case z hz
      · have h' := nonneg_case (-z) (by omega)
        rw [neg_neg] at h'
        omega
  · rintro ⟨hmono, hodd⟩ n clock s
    exact update_color hmono hodd clock s

/-- The continuous-time generator tested against a real function on words. -/
def generator {n : ℕ} (rate : Clock n → ℝ) (test : Word n → ℝ) (s : Word n) : ℝ :=
  ∑ clock, rate clock * (test (update clock s) - test s)

/-- Stationarity of weights supported on the supplied finite set of words. -/
def Stationary {n : ℕ} (states : Finset (Word n)) (rate : Clock n → ℝ)
    (weight : Word n → ℝ) : Prop :=
  ∀ test : Word n → ℝ, ∑ s ∈ states, weight s * generator rate test s = 0

/-- Aggregate the weights of all fine states over a point of the projected space. -/
noncomputable def pushforward {A B : Type*} [DecidableEq B] (states : Finset A)
    (project : A → B) (weight : A → ℝ) (t : B) : ℝ :=
  ∑ s ∈ states.filter (fun s => project s = t), weight s

theorem sum_pushforward {A B : Type*} [DecidableEq B] (states : Finset A)
    (project : A → B) (weight : A → ℝ) (test : B → ℝ) :
    ∑ t ∈ states.image project, pushforward states project weight t * test t =
      ∑ s ∈ states, weight s * test (project s) := by
  calc
    _ = ∑ t ∈ states.image project, ∑ s ∈ states.filter (fun s => project s = t),
        weight s * test (project s) := by
      apply sum_congr rfl
      intro t _
      rw [pushforward, sum_mul]
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
    _ = _ := sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem project hs) _

/-- The equality holds for arbitrary boundary rates and arbitrary finite profiles. -/
theorem stationary_pushforward {n : ℕ} (states : Finset (Word n))
    (rate : Clock n → ℝ) (weight : Word n → ℝ) {f : ℤ → ℤ}
    (hmono : Monotone f) (hodd : ∀ z, f (-z) = -f z)
    (hstat : Stationary states rate weight) [DecidableEq (Word n)] :
    Stationary (states.image (colorWord f)) rate (pushforward states (colorWord f) weight) := by
  intro test
  rw [sum_pushforward]
  have hgen (s : Word n) :
      generator rate test (colorWord f s) = generator rate (test ∘ colorWord f) s := by
    unfold generator
    apply sum_congr rfl
    intro clock _
    simp only [Function.comp_apply, update_color hmono hodd]
  simp only [hgen]
  exact hstat (test ∘ colorWord f)

/-- The generator of a lift whose arcs carry clock indices. Each arc of a
particular color receives the same rate. -/
def liftGenerator {A : Type*} {n : ℕ} (outgoing : A → Clock n → List A)
    (rate : Clock n → ℝ) (test : A → ℝ) (s : A) : ℝ :=
  ∑ clock, rate clock * ((outgoing s clock).map (fun t => test t - test s)).sum

private theorem sum_visible {A : Type*} [DecidableEq A] (test : A → ℝ) (s : A)
    (targets : List A) :
    (targets.map (fun t => test t - test s)).sum =
      ((targets.filter (fun t => t ≠ s)).map (fun t => test t - test s)).sum := by
  induction targets with
  | nil => rfl
  | cons t targets ih =>
    by_cases h : t = s
    · subst t
      simp [ih]
    · simp [h, ih]

/-- In the observable generator, all invisible arcs contribute zero. It is
enough to check the visible destination separately for each clock. -/
theorem lift_projects {A : Type*} {n : ℕ} [DecidableEq (Word n)]
    (outgoing : A → Clock n → List A) (project : A → Word n)
    (hproject : ∀ a clock,
      ((outgoing a clock).map project).filter (fun t => t ≠ project a) =
        if update clock (project a) = project a then [] else [update clock (project a)])
    (rate : Clock n → ℝ) (test : Word n → ℝ) (a : A) :
    liftGenerator outgoing rate (test ∘ project) a = generator rate test (project a) := by
  unfold liftGenerator generator
  apply sum_congr rfl
  intro clock _
  congr 1
  change ((outgoing a clock).map ((fun t => test t - test (project a)) ∘ project)).sum = _
  rw [← List.map_map]
  rw [sum_visible, hproject]
  by_cases h : update clock (project a) = project a <;> simp [h]

theorem stationary_lift {A : Type*} {n : ℕ} [DecidableEq (Word n)]
    (outgoing : A → Clock n → List A) (project : A → Word n)
    (hproject : ∀ a clock,
      ((outgoing a clock).map project).filter (fun t => t ≠ project a) =
        if update clock (project a) = project a then [] else [update clock (project a)])
    (states : Finset A) (weight : A → ℝ) (rate : Clock n → ℝ)
    (hstat : ∀ test : A → ℝ, ∑ s ∈ states, weight s * liftGenerator outgoing rate test s = 0) :
    Stationary (states.image project) rate (pushforward states project weight) := by
  intro test
  rw [sum_pushforward]
  simp_rw [← lift_projects outgoing project hproject rate test]
  exact hstat (test ∘ project)

abbrev RankTwoState := Fin 8

/-- The eight signed words with one particle of each magnitude 1 and 2. -/
def rankTwoWord (i : RankTwoState) : Word 1 :=
  ![![1,2], ![1,-2], ![-2,1], ![2,1], ![-2,-1], ![2,-1], ![-1,2], ![-1,-2]] i

def rankTwoNext (clock : Clock 1) (i : RankTwoState) : RankTwoState :=
  match clock with
  | .inl false => ![0,1,3,3,5,5,0,1] i
  | .inl true => ![1,1,4,5,4,5,7,7] i
  | .inr _ => ![0,2,2,0,4,6,6,4] i

theorem rankTwo_transitions (clock : Clock 1) (i : RankTwoState) :
    update clock (rankTwoWord i) = rankTwoWord (rankTwoNext clock i) := by
  have h : ∀ c x y, update c (rankTwoWord x) y = rankTwoWord (rankTwoNext c x) y := by
    decide
  funext y
  exact h clock i y

noncomputable def rankTwoRates (a b : ℝ) (clock : Clock 1) : ℝ :=
  match clock with
  | .inl false => a
  | .inl true => b
  | .inr _ => 1

/-- Unnormalized stationary probabilities at species distribution (2,1). -/
noncomputable def rankTwoWeight (a b : ℝ) (i : RankTwoState) : ℝ :=
  ![a^2 * (a+b+a*b), (a+b) * a^2*b*(b+1), a^2*b*(b+1), a^3*b,
    b^2 * (a+b+a*b), (a+b) * a*b^2*(a+1), a*b^2*(a+1), a*b^3] i

theorem rankTwo_balance (a b : ℝ) (test : Word 1 → ℝ) :
    ∑ i : RankTwoState, rankTwoWeight a b i *
      generator (rankTwoRates a b) test (rankTwoWord i) = 0 := by
  simp [generator, rankTwo_transitions, Fintype.sum_sum_type,
    Fin.sum_univ_succ, rankTwoRates, rankTwoWeight, rankTwoNext]
  ring

theorem rankTwo_normalization (a b : ℝ) :
    ∑ i : RankTwoState, rankTwoWeight a b i =
      (a^2 + b^2 + a*b + a*b*(a+b)) * (2*a*b+a+b) := by
  simp [Fin.sum_univ_succ, rankTwoWeight]
  ring

theorem rankTwo_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : RankTwoState) :
    0 < rankTwoWeight a b i := by
  fin_cases i <;> simp [rankTwoWeight] <;> positivity

end OpenTasep

#print axioms OpenTasep.characterize_colorings
#print axioms OpenTasep.stationary_pushforward
#print axioms OpenTasep.stationary_lift
#print axioms OpenTasep.rankTwo_balance
#print axioms OpenTasep.rankTwo_normalization
