import OMAReductions.R_oeis_a339991_R2
import Mathlib

-- Reduction oeis-a339991.R2.H1.R1 of step oeis-a339991.R2.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a339991_R2_H1_R1


/-!
Truncating the square does not require divisibility by the power of two.
The rounding error can nevertheless be controlled on a closed path
by rotating it to its minimum m. For length L put D = 2^L - 1. The
weighted sum K of shift widths satisfies (m-1)^D < 2^K < m^D.
Each K gives at most one candidate, and multiples of D give none.
-/

open Finset

lemma bounds {x y w : ℕ} (hx : 1 < x) (h : y = (x^2-1)/2^w) :
    2^w*y < x^2 ∧ x^2 ≤ 2^w*(y+1) := by
  subst y
  have h₁ := Nat.mul_div_le (x^2-1) (2^w)
  have h₂ := Nat.lt_mul_div_succ (x^2-1) (by positivity : 0 < 2^w)
  have := Nat.pow_le_pow_left (show 2 ≤ x from hx) 2
  omega

lemma nonmultiple {p k d : ℕ} (lo : (p-1)^d < 2^k) (hi : 2^k < p^d) : ¬d ∣ k := by
  rintro ⟨j, rfl⟩
  rw [mul_comm d j, pow_mul] at lo hi
  rcases le_or_gt p (2^j) with h | h
  · exact hi.not_ge (Nat.pow_le_pow_left h _)
  · exact lo.not_ge (Nat.pow_le_pow_left (by omega) _)

lemma unique_start {m n k d : ℕ} (hm : (m-1)^d < 2^k ∧ 2^k < m^d)
    (hn : (n-1)^d < 2^k ∧ 2^k < n^d) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact ((hn.1.trans hm.2).not_ge (Nat.pow_le_pow_left (by omega) _)).elim
  · exact h
  · exact ((hm.1.trans hn.2).not_ge (Nat.pow_le_pow_left (by omega) _)).elim

/-- One step of the weighted estimate, with strict inequalities even
when the inductive bounds are weak. -/
lemma advance {m x y w d k : ℕ} (hm : 1 < m) (hx : m ≤ x) (hy : m ≤ y)
    (he : y = (x^2-1)/2^w)
    (hlo : (m-1)^d*m ≤ 2^k*x) (hhi : 2^k*x ≤ m^d*m) :
    (m-1)^(d+d+1)*m < 2^(k+k+w)*y ∧ 2^(k+k+w)*y < m^(d+d+1)*m := by
  obtain ⟨hu, hl⟩ := bounds (hm.trans_le hx) he
  have hs : (y+1)*(m-1) < y*m := by
    have ha : m-1+1=m := by omega
    nlinarith [congrArg (fun t => y*t) ha]
  have hw : x^2*(m-1) < 2^w*y*m := calc
    _ ≤ 2^w*(y+1)*(m-1) := Nat.mul_le_mul_right _ hl
    _ = 2^w*((y+1)*(m-1)) := by ring
    _ < 2^w*(y*m) := Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = _ := by ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := m)
    calc
      _ = ((m-1)^d*m)^2*(m-1) := by rw [pow_succ, pow_add]; ring
      _ ≤ (2^k*x)^2*(m-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo 2)
      _ = (2^k)^2*(x^2*(m-1)) := by ring
      _ < (2^k)^2*(2^w*y*m) := Nat.mul_lt_mul_of_pos_left hw (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
  · calc
      _ = (2^k)^2*(2^w*y) := by rw [pow_add, pow_add]; ring
      _ < (2^k)^2*x^2 := Nat.mul_lt_mul_of_pos_left hu (by positivity)
      _ = (2^k*x)^2 := by ring
      _ ≤ (m^d*m)^2 := Nat.pow_le_pow_left hhi 2
      _ = _ := by rw [pow_succ m (d+d), pow_add]; ring

lemma degree_succ (i : ℕ) :
    2^(i+1)-1 = (2^i-1)+(2^i-1)+1 := by
  rw [pow_succ]
  have : 0 < 2^i := by positivity
  omega

lemma path_bounds {f : ℕ → ℕ} {m L : ℕ} (hm : 1 < m) (hs : f 0 = m)
    (hl : ∀ i ≤ L, m ≤ f i)
    (he : ∀ i < L, ∃ w : ℕ, f (i+1) = ((f i)^2-1)/2^w) (hL : 0 < L) :
    ∃ k : ℕ, (m-1)^(2^L-1)*m < 2^k*f L ∧ 2^k*f L < m^(2^L-1)*m := by
  induction L with
  | zero => omega
  | succ i ih =>
    obtain ⟨w, hw⟩ := he i (by omega)
    obtain ⟨k, h₁, h₂⟩ : ∃ k : ℕ, (m-1)^(2^i-1)*m ≤ 2^k*f i ∧
        2^k*f i ≤ m^(2^i-1)*m := by
      by_cases h : i = 0
      · subst i; exact ⟨0, by simp [hs]⟩
      obtain ⟨k, ha, hb⟩ := ih (fun j hj => hl j (by omega))
        (fun j hj => he j (by omega)) (by omega)
      exact ⟨k, ha.le, hb.le⟩
    refine ⟨k+k+w, ?_⟩
    rw [degree_succ]
    exact advance hm (hl _ (by omega)) (hl _ (by omega)) hw h₁ h₂


/-- Among prime prefixes the first one encountered has the largest value. -/
lemma jump_eq {x y : ℕ} (hp : y.Prime) (ho : Odd y)
    (he : ∃ w : ℕ, y = (x^2-1)/2^w ∧ ∀ j < w,
      ¬ (((x^2-1)/2^j).Prime ∧ Odd ((x^2-1)/2^j))) :
    sSup {z : ℕ | z.Prime ∧ Odd z ∧ ∃ w : ℕ, z = (x^2-1)/2^w} = y := by
  obtain ⟨w, hw, skip⟩ := he
  apply IsGreatest.csSup_eq
  refine ⟨⟨hp, ho, w, hw⟩, ?_⟩
  rintro z ⟨hz, hzo, j, rfl⟩
  have hle : w ≤ j := le_of_not_gt fun h => skip j h ⟨hz, hzo⟩
  rw [hw]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hle) (by positivity)

/-- Rotate at a minimum. The extra copy of the first point at the
endpoint is used only to justify the edge crossing the last index. -/
lemma normalize {L : ℕ} (hL : 0 < L) (path : ℕ → ℕ) (closed : path L = path 0)
    (hp : ∀ i < L, (path i).Prime ∧ Odd (path i))
    (hmin5 : ∀ i < L, 5 ≤ path i)
    (he : ∀ i < L, ∃ w : ℕ, path (i+1) = ((path i)^2-1)/2^w ∧ ∀ j < w,
      ¬ ((((path i)^2-1)/2^j).Prime ∧ Odd (((path i)^2-1)/2^j))) :
    let jump := fun x : ℕ => sSup {y : ℕ | y.Prime ∧ Odd y ∧
    ∃ w : ℕ, y = (x^2-1)/2^w}
    ∃ m k t : ℕ, 2 ≤ t ∧ t ≤ L ∧ m ≤ path 0 ∧ 5 ≤ m ∧ m.Prime ∧ Odd m ∧
      (m-1)^(2^t-1) < 2^k ∧ 2^k < m^(2^t-1) ∧
      (∀ i : ℕ, 0 < i → i < t → m < jump^[i] m) ∧ jump^[t] m = m := by
  intro jump
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range L) path ⟨0, mem_range.mpr hL⟩
  have hj' := mem_range.mp hj
  let f := fun i : ℕ => path ((j+i)%L)
  have hs : f 0 = path j := by simp [f, Nat.mod_eq_of_lt hj']
  have hf : f L = path j := by simp [f, Nat.mod_eq_of_lt hj']
  have ha (i : ℕ) : (f i).Prime ∧ Odd (f i) := hp _ (Nat.mod_lt _ hL)
  have hb (i : ℕ) : path ((j+i)%L+1) = f (i+1) := by
    have hi := Nat.mod_lt (j+i) hL
    unfold f
    rw [← Nat.add_assoc j i 1, ← Nat.mod_add_mod (j+i) L 1]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with lt | eq
    · rw [Nat.mod_eq_of_lt lt]
    · change (j+i)%L + 1 = L at eq
      rw [eq, Nat.mod_self, closed]
  have hstep (i : ℕ) : jump (f i) = f (i+1) ∧
      ∃ w : ℕ, f (i+1) = ((f i)^2-1)/2^w := by
    have edge := he _ (Nat.mod_lt (j+i) hL)
    rw [hb i] at edge
    exact ⟨jump_eq (ha _).1 (ha _).2 edge, edge.choose, edge.choose_spec.1⟩
  have heq (i : ℕ) : jump^[i] (path j) = f i := by
    induction i with
    | zero => exact hs.symm
    | succ i ih => rw [Function.iterate_succ_apply', ih, (hstep i).1]
  obtain ⟨hpr, hod⟩ := hp j hj'
  have hl (i : ℕ) (_ : i ≤ L) : path j ≤ f i := hmin _ (mem_range.mpr (Nat.mod_lt _ hL))
  let T := (Icc 1 L).filter (fun i => f i = path j)
  have hT : T.Nonempty := ⟨L, mem_filter.mpr ⟨mem_Icc.mpr ⟨hL, le_rfl⟩, hf⟩⟩
  let t := T.min' hT
  have ht : t ∈ T := min'_mem _ hT
  obtain ⟨htr, htf⟩ := mem_filter.mp ht
  obtain ⟨htp, htL⟩ := mem_Icc.mp htr
  obtain ⟨k, hlo, hhi⟩ := path_bounds hpr.one_lt hs
    (fun i hi => hl i (hi.trans htL)) (fun i _ => (hstep i).2) htp
  rw [htf] at hlo hhi
  have lo := Nat.lt_of_mul_lt_mul_right hlo
  have hi := Nat.lt_of_mul_lt_mul_right hhi
  have ht2 : 2 ≤ t := by
    by_contra! h
    have hn := nonmultiple lo hi
    rw [show t = 1 by omega] at hn
    exact hn (one_dvd _)
  refine ⟨path j, k, t, ht2, htL, hmin 0 (mem_range.mpr hL), hmin5 j hj',
    hpr, hod, lo, hi, ?_, (heq t).trans htf⟩
  intro i hi₀ hit
  rw [heq]
  refine lt_of_le_of_ne (hl i (hit.le.trans htL)) fun h => hit.not_ge ?_
  exact min'_le T i (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi₀, hit.le.trans htL⟩, h.symm⟩)


/-- The possible minima in the first B bits admit at most B*D indices,
regardless of how large the intermediate vertices become. -/
lemma candidate_count {B d : ℕ} (S : Finset ℕ)
    (hs : ∀ m ∈ S, m ≤ 2^B ∧ ∃ k : ℕ, (m-1)^d < 2^k ∧ 2^k < m^d) :
    S.card ≤ B*d := by
  choose! k hk using fun m h => (hs m h).2
  rw [← card_range (B*d)]
  refine card_le_card_of_injOn k ?_ ?_
  · intro m hm
    have hu := (hk m hm).2.trans_le (Nat.pow_le_pow_left (hs m hm).1 d)
    rw [← pow_mul] at hu
    exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu)
  · intro m hm n hn he
    have hw := hk m hm
    rw [he] at hw
    exact unique_start hw (hk n hn)

lemma prime_certificate {q : ℕ} (h : 1 < q) (hlim : q ≤ 1300^2)
    (hc : q.Coprime (Nat.factorial 1300)) : q.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hsmall := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hsq.trans hlim)
  have hp := Nat.minFac_prime h.ne'
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd q)
    (Nat.dvd_factorial hp.pos hsmall))

/-- A certificate for two steps needs primality at the first stop,
small divisors for all skipped prefixes, and two adjacent prefixes of
the next square straddling the starting value. -/
lemma two_certificate (m q w v : ℕ) (hm : 0 < m)
    (hq : q.Prime) (ho : Odd q) (he : q = (m^2-1)/2^w)
    (skip : ∀ j < w, ∃ d < 20, 1 < d ∧ d < (m^2-1)/2^j ∧ d ∣ (m^2-1)/2^j)
    (h₁ : m < (q^2-1)/2^v) (h₂ : (q^2-1)/2^(v+1) < m) :
    let jump := fun x : ℕ => sSup {y : ℕ | y.Prime ∧ Odd y ∧
    ∃ w : ℕ, y = (x^2-1)/2^w}
    jump^[2] m ≠ m := by
  intro jump
  have hfirst : jump m = q := by
    refine jump_eq hq ho ⟨w, he, ?_⟩
    intro j hj h
    obtain ⟨d, _, hd, hlt, hdiv⟩ := skip j hj
    rcases h.1.eq_one_or_self_of_dvd d hdiv with eq | eq <;> omega
  change jump (jump m) ≠ m
  rw [hfirst]
  intro hret
  let U := {z : ℕ | z.Prime ∧ Odd z ∧ ∃ j : ℕ, z = (q^2-1)/2^j}
  change sSup U = m at hret
  have hne : U.Nonempty := by
    by_contra hu
    have he' : sSup U ≤ 0 := csSup_le' (fun z hz => (hu ⟨z, hz⟩).elim)
    omega
  have hbd : BddAbove U := by
    refine ⟨q^2-1, ?_⟩
    rintro z ⟨_, _, j, rfl⟩
    exact Nat.div_le_self _ _
  have hmU : m ∈ U := hret ▸ Nat.sSup_mem hne hbd
  obtain ⟨j, hj⟩ := hmU.2.2
  rcases le_or_gt j v with h | h
  · have hle : (q^2-1)/2^v ≤ (q^2-1)/2^j :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by positivity)
    omega
  · have hle : (q^2-1)/2^j ≤ (q^2-1)/2^(v+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by positivity)
    omega


lemma root_index {m d k : ℕ} (hm : 1 < m)
    (h₁ : (m-1)^d < 2^k) (h₂ : 2^k < m^d) :
    Nat.nthRoot d (2^k) + 1 = m := by
  have h : 2^k < (m-1+1)^d := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [Nat.nthRoot_eq_of_le_of_lt h₁.le h]
  omega

/- For a two-step return, the degree is 3. A single small divisor
eliminates each remaining composite cube-root candidate below K = 82. -/
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8192 in
lemma small_cube {k : ℕ} (hk : k < 82) (hn : ¬3 ∣ k)
    {m : ℕ} (he : Nat.nthRoot 3 (2^k) + 1 = m) (h5 : 5 ≤ m) (hp : m.Prime) :
    m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 41 ∨ m = 1291 ∨ m = 3251 ∨ m = 82571 := by
  have check : ∀ i < 82, ¬3 ∣ i →
      let n := Nat.nthRoot 3 (2^i) + 1
      5 ≤ n → (∃ d < 72, 1 < d ∧ d < n ∧ d ∣ n) ∨
      n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 41 ∨ n = 1291 ∨ n = 3251 ∨ n = 82571 := by
    dsimp only
    decide +kernel
  subst m
  rcases check k hk hn h5 with ⟨d, _, hd, hlt, hdiv⟩ | ok
  · rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega
  · exact ok

set_option maxRecDepth 16384 in
lemma two_small {k : ℕ} (hk : k < 82) (hn : ¬3 ∣ k)
    {m : ℕ} (he : Nat.nthRoot 3 (2^k) + 1 = m) (h5 : 5 ≤ m) (hp : m.Prime) :
    let jump := fun x : ℕ => sSup {y : ℕ | y.Prime ∧ Odd y ∧
    ∃ w : ℕ, y = (x^2-1)/2^w}
    jump^[2] m ≠ m := by
  rcases small_cube hk hn he h5 hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_certificate 7 3 4 0 (by decide)
      (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 11 7 4 2 (by decide)
      (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 13 5 5 0 (by decide)
      (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 41 13 7 2 (by decide)
      (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 1291 26041 6 19 (by decide)
      (prime_certificate (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 3251 10321 10 14 (by decide)
      (prime_certificate (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact two_certificate 82571 1664543 12 25 (by decide)
      (prime_certificate (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

/-- Replace the supremum over all widths by a finite test on bit positions. -/
lemma finite_jump :
    (fun x : ℕ => sSup {y : ℕ | y.Prime ∧ Odd y ∧
    ∃ w : ℕ, y = (x^2-1)/2^w}) =
    (fun x : ℕ =>
    let pref := fun w : ℕ => (x^2-1)/2^w
    ((Finset.range (Nat.log 2 (x^2) + 1)).filter
      (fun w => (pref w).Prime ∧ Odd (pref w))).sup pref) := by
  funext x
  let U := {y : ℕ | y.Prime ∧ Odd y ∧ ∃ w : ℕ, y = (x^2-1)/2^w}
  have hbd : BddAbove U := by
    refine ⟨x^2-1, ?_⟩
    rintro z ⟨_, _, j, rfl⟩
    exact Nat.div_le_self _ _
  apply le_antisymm
  · apply csSup_le'
    rintro y ⟨hp, ho, j, rfl⟩
    have hw : 2^j ≤ x^2 := by
      by_contra! h
      have hz := Nat.div_eq_of_lt (show x^2-1 < 2^j by omega)
      rw [hz] at hp
      exact Nat.not_prime_zero hp
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hw
    exact le_sup (f := fun w => (x^2-1)/2^w)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl), hp, ho⟩)
  · refine Finset.sup_le fun w hw => ?_
    obtain ⟨_, hp, ho⟩ := mem_filter.mp hw
    exact le_csSup hbd ⟨hp, ho, w, rfl⟩

/-- Unconditional exclusion for period two with an initial prime
at most 2^27. There is no bound on the intermediate vertex. -/
lemma two_large (path : ℕ → ℕ) (closed : path 2 = path 0)
    (hp : ∀ i < 2, (path i).Prime ∧ Odd (path i))
    (hm : ∀ i < 2, 5 ≤ path i)
    (he : ∀ i < 2, ∃ w : ℕ, path (i+1) = ((path i)^2-1)/2^w ∧ ∀ j < w,
      ¬ ((((path i)^2-1)/2^j).Prime ∧ Odd (((path i)^2-1)/2^j))) :
    2^27 < path 0 := by
  obtain ⟨m, k, t, ht, ht', hmin, h5, hpr, _, hl, hu, _, hret⟩ :=
    normalize (by decide) path closed hp hm he
  have : t = 2 := by omega
  subst t
  have hlo : (m-1)^3 < 2^k := hl
  have hhi : 2^k < m^3 := hu
  have hroot := root_index (by omega : 1 < m) hlo hhi
  have hk : 82 ≤ k := le_of_not_gt fun h =>
    two_small h (nonmultiple hlo hhi) hroot h5 hpr hret
  have ht : (2^27)^3 < m^3 := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 27*3 < k)).trans hhi
  exact ((Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp ht).trans_le hmin


/-- Two-step candidates beyond the certified range. Each exponent
specifies one integer to test, with no search over a second prime. -/
def H1 : Prop :=
  let jump := fun x : ℕ =>
    let pref := fun w : ℕ => (x^2-1)/2^w
    ((Finset.range (Nat.log 2 (x^2) + 1)).filter
      (fun w => (pref w).Prime ∧ Odd (pref w))).sup pref
  ∀ k : ℕ, 82 ≤ k → ¬3 ∣ k →
    let m := Nat.nthRoot 3 (2^k) + 1
    m.Prime → Odd m → m < jump m → jump (jump m) ≠ m

/-- First returns of longer period. For each fixed t and k this is a
finite deterministic test. A fall to or below the start before t
immediately disqualifies the candidate. -/
def H2 : Prop :=
  let jump := fun x : ℕ =>
    let pref := fun w : ℕ => (x^2-1)/2^w
    ((Finset.range (Nat.log 2 (x^2) + 1)).filter
      (fun w => (pref w).Prime ∧ Odd (pref w))).sup pref
  ∀ t k : ℕ, 3 ≤ t → ¬(2^t-1) ∣ k →
    let m := Nat.nthRoot (2^t-1) (2^k) + 1
    5 ≤ m → m.Prime → Odd m →
      (∀ i : ℕ, 0 < i → i < t → m < jump^[i] m) → jump^[t] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a339991_R2.H1 := by
  intro pairs longer L hL path chain closed
  have hpr (i : ℕ) (hi : i < L) : (path i).Prime ∧ Odd (path i) :=
    ⟨(chain i hi).1.1, (chain i hi).1.2.1⟩
  have h5 (i : ℕ) (hi : i < L) : 5 ≤ path i := by
    have hp := (hpr i hi).1.two_le
    have ho := Nat.odd_iff.mp (hpr i hi).2
    have hn : path i ≠ 3 := ((chain i hi).1.2.2 1).1
    omega
  obtain ⟨m, k, t, ht, _, _, hm, hp, ho, hl, hu, hfirst, hret⟩ :=
    normalize hL path closed hpr h5 (fun i hi => (chain i hi).2)
  have hn := nonmultiple hl hu
  have hroot := root_index hp.one_lt hl hu
  rcases eq_or_lt_of_le ht with he | ht'
  · subst t
    have heq : Nat.nthRoot 3 (2^k) + 1 = m := hroot
    have h3 : ¬3 ∣ k := hn
    rcases lt_or_ge k 82 with h | h
    · exact two_small h h3 heq hm hp hret
    rw [finite_jump] at hfirst hret
    have hc := pairs k h h3
    rw [heq] at hc
    exact hc hp ho (hfirst 1 (by decide) (by decide)) hret
  · rw [finite_jump] at hfirst hret
    have hc := longer t k ht' hn
    rw [hroot] at hc
    exact hc hm hp ho hfirst hret

end OMA.R_oeis_a339991_R2_H1_R1
