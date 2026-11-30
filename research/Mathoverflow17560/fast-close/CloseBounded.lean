import CloseLogCertificate

/-! A checked integer bracket excludes a nonintegral two-base exponent. -/

namespace TwoBasesClose

open Finset

noncomputable def scaledLog (n : ℕ) : ℝ := (scale : ℝ)*Real.log n

private theorem scaled_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ scaledLog n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn')

private theorem scaled_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    scaledLog m ≤ scaledLog n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hm' hmn') (Nat.cast_nonneg _)

theorem product_bounds_with {lo hi : ℕ → ℕ}
    (hbounds : ∀ n, 0 < n → (lo n : ℝ) ≤ scaledLog n ∧ scaledLog n ≤ (hi n : ℝ))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (lo a : ℝ)*lo b ≤ scaledLog a*scaledLog b ∧
    scaledLog a*scaledLog b ≤ (hi a : ℝ)*hi b := by
  obtain ⟨hla,hua⟩ := hbounds a ha
  obtain ⟨hlb,hub⟩ := hbounds b hb
  exact ⟨mul_le_mul hla hlb (Nat.cast_nonneg _) (scaled_nonneg ha),
    mul_le_mul hua hub (scaled_nonneg hb) (Nat.cast_nonneg _)⟩

def checkRowWith (lo hi : ℕ → ℕ) (m label : ℕ) : Bool :=
  if m = 2 ^ m.log2 then true
  else decide (0 < label ∧ hi label * hi 2 < lo m * lo 3 ∧ hi m * hi 3 < lo (label+1) * lo 2)

def checkRow : ℕ → ℕ → Bool := checkRowWith lower upper

/-- A successful row covers one possible integer value of 2^x. -/
theorem row_sound_with {lo hi : ℕ → ℕ}
    (hbounds : ∀ j, 0 < j → (lo j : ℝ) ≤ scaledLog j ∧ scaledLog j ≤ (hi j : ℝ))
    {x : ℝ} {m n label : ℕ} (hm : (2 : ℝ)^x = m) (hn : (3 : ℝ)^x = n)
    (check : checkRowWith lo hi m label = true) : ∃ k : ℕ, x = k := by
  unfold checkRowWith at check
  split at check <;> rename_i hp
  · refine ⟨m.log2, (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ)<2)).injective ?_⟩
    rw [Real.rpow_natCast, hm]
    exact_mod_cast hp
  · obtain ⟨ha, hlo, hhi⟩ := of_decide_eq_true check
    have hmR : (0 : ℝ) < m := hm ▸ Real.rpow_pos_of_pos (by norm_num) x
    have hnR : (0 : ℝ) < n := hn ▸ Real.rpow_pos_of_pos (by norm_num) x
    have hm' : 0 < m := by exact_mod_cast hmR
    have hn' : 0 < n := by exact_mod_cast hnR
    have hmul : scaledLog n * scaledLog 2 = scaledLog m * scaledLog 3 := by
      unfold scaledLog
      rw [← hn, ← hm, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
      ring
    have under : scaledLog label * scaledLog 2 < scaledLog m * scaledLog 3 := by
      calc
        _ ≤ (hi label : ℝ)*hi 2 := (product_bounds_with hbounds ha (by decide)).2
        _ < (lo m : ℝ)*lo 3 := by exact_mod_cast hlo
        _ ≤ _ := (product_bounds_with hbounds hm' (by decide)).1
    have upperIneq : scaledLog m * scaledLog 3 < scaledLog (label+1) * scaledLog 2 := by
      calc
        _ ≤ (hi m : ℝ)*hi 3 := (product_bounds_with hbounds hm' (by decide)).2
        _ < (lo (label+1) : ℝ)*lo 2 := by exact_mod_cast hhi
        _ ≤ _ := (product_bounds_with hbounds (by omega) (by decide)).1
    have hno : ¬n ≤ label := by
      intro hle
      have h := mul_le_mul_of_nonneg_right (scaled_mono hn' hle) (scaled_nonneg (by decide : 0 < 2))
      rw [hmul] at h
      exact not_le_of_gt under h
    have hno' : ¬label+1 ≤ n := by
      intro hle
      have h := mul_le_mul_of_nonneg_right (scaled_mono (by omega : 0 < label+1) hle)
        (scaled_nonneg (by decide : 0 < 2))
      rw [hmul] at h
      exact not_le_of_gt upperIneq h
    omega

theorem row_sound {x : ℝ} {m n label : ℕ} (hm : (2 : ℝ)^x = m) (hn : (3 : ℝ)^x = n)
    (check : checkRow m label = true) : ∃ k : ℕ, x = k :=
  row_sound_with (fun _ hn => log_bounds hn) hm hn check

def checkBlockWith (test : ℕ → ℕ → Bool) (start : ℕ) (labels : List ℕ) : Bool :=
  (labels.zipIdx start).all (fun p => test p.2 p.1)

def checkBlock : ℕ → List ℕ → Bool := checkBlockWith checkRow

theorem block_row_with {test : ℕ → ℕ → Bool} {start m : ℕ} {labels : List ℕ} (h : checkBlockWith test start labels = true)
    (hlo : start ≤ m) (hhi : m < start+labels.length) : ∃ z : ℕ, test m z = true := by
  let i := m-start
  have hi : i < labels.length := by dsimp [i]; omega
  have hz : i < (labels.zipIdx start).length := by simpa using hi
  have hget := List.getElem_mem (l := labels.zipIdx start) (n := i) (h := hz)
  have htest := List.all_eq_true.mp h _ hget
  rw [List.getElem_zipIdx] at htest
  have hi' : start+i = m := by dsimp [i]; omega
  exact ⟨_, by simpa [hi', Nat.add_comm i start] using htest⟩


/-- Every positive integer below the upper boundary has a checked row. -/
def CheckedBelowWith (test : ℕ → ℕ → Bool) (boundary : ℕ) : Prop :=
  ∀ m, 0 < m → m < boundary → ∃ label, test m label = true

abbrev CheckedBelow : ℕ → Prop := CheckedBelowWith checkRow

theorem initial_with (test : ℕ → ℕ → Bool) : CheckedBelowWith test 1 := by
  intro m h1 h2
  omega

/-- Every integer in a half-open interval has a checked row. -/
def CheckedRange (test : ℕ → ℕ → Bool) (start boundary : ℕ) : Prop :=
  ∀ m, start ≤ m → m < boundary → ∃ label, test m label = true

theorem range_of_block {test : ℕ → ℕ → Bool} {start boundary : ℕ} {labels : List ℕ}
    (hlen : start+labels.length = boundary)
    (hcheck : checkBlockWith test start labels = true) : CheckedRange test start boundary := by
  intro m hm hend
  exact block_row_with hcheck hm (by omega)

theorem join_ranges {test : ℕ → ℕ → Bool} {start mid boundary : ℕ}
    (left : CheckedRange test start mid) (right : CheckedRange test mid boundary) :
    CheckedRange test start boundary := by
  intro m hstart hend
  by_cases hm : m < mid
  · exact left m hstart hm
  · exact right m (by omega) hend

theorem checked_below_of_range {test : ℕ → ℕ → Bool} {boundary : ℕ}
    (h : CheckedRange test 1 boundary) : CheckedBelowWith test boundary :=
  fun m hm hend => h m hm hend

theorem extend_with {test : ℕ → ℕ → Bool} {start boundary : ℕ} {labels : List ℕ}
    (hprev : CheckedBelowWith test start) (hlen : start+labels.length = boundary)
    (hnew : checkBlockWith test start labels = true) : CheckedBelowWith test boundary := by
  intro m hp hb
  by_cases hm : m < start
  · exact hprev m hp hm
  · exact block_row_with hnew (by omega) (by omega)

theorem bounded_exponent_with {test : ℕ → ℕ → Bool}
    (hrow : ∀ {x : ℝ} {m n z : ℕ}, (2 : ℝ)^x = m → (3 : ℝ)^x = n →
      test m z = true → ∃ j : ℕ, x = j)
    {x : ℝ} {k : ℕ} (hk : CheckedBelowWith test (2^k+1))
    (hxb : x ≤ k)
    (hm : ∃ m : ℕ, (2 : ℝ)^x = m) (hn : ∃ n : ℕ, (3 : ℝ)^x = n) :
    ∃ j : ℕ, x = j := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨n,hn⟩ := hn
  have hp : (0 : ℝ) < m := hm ▸ Real.rpow_pos_of_pos (by norm_num) x
  have hp' : 0 < m := by exact_mod_cast hp
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxb
  rw [Real.rpow_natCast, hm] at hb
  have hmb : m ≤ (2 : ℕ)^k := by exact_mod_cast hb
  obtain ⟨label, ht⟩ := hk m hp' (by omega)
  exact hrow hm hn ht

theorem initial : CheckedBelow 1 := initial_with checkRow

theorem extend {start boundary : ℕ} {labels : List ℕ}
    (hprev : CheckedBelow start) (hlen : start+labels.length = boundary)
    (hnew : checkBlock start labels = true) : CheckedBelow boundary :=
  extend_with hprev hlen hnew

theorem bounded_exponent {x : ℝ} {k : ℕ} (hk : CheckedBelow (2^k+1))
    (hxb : x ≤ k)
    (hm : ∃ m : ℕ, (2 : ℝ)^x = m) (hn : ∃ n : ℕ, (3 : ℝ)^x = n) :
    ∃ j : ℕ, x = j := bounded_exponent_with row_sound hk hxb hm hn


end TwoBasesClose

#print axioms TwoBasesClose.row_sound
#print axioms TwoBasesClose.block_row_with
