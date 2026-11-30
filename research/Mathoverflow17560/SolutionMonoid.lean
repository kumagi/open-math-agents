import SixBase

/-! The natural-output exponents, if there is a noninteger example,
form a free additive monoid on the exponents 1 and one irrational generator. -/

namespace TwoBases

def HasRatPower (b : ℕ) (x : ℝ) : Prop := ∃ r : ℚ, (b : ℝ)^x = r

def HasNatPower (b : ℕ) (x : ℝ) : Prop := ∃ n : ℕ, (b : ℝ)^x = n

def NaturalExponents (x : ℝ) : Prop := HasNatPower 2 x ∧ HasNatPower 3 x

theorem rat_of_nat_power {b : ℕ} {x : ℝ} : HasNatPower b x → HasRatPower b x := by
  rintro ⟨n, hn⟩
  exact ⟨n, by simpa using hn⟩

def rationalExponents : AddSubgroup ℝ where
  carrier := {x | HasRatPower 2 x ∧ HasRatPower 3 x}
  zero_mem' := ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    exact ⟨⟨r*v, by rw [Real.rpow_add (by norm_num), hr, hv, Rat.cast_mul]⟩,
      ⟨s*w, by rw [Real.rpow_add (by norm_num), hs, hw, Rat.cast_mul]⟩⟩
  neg_mem' := by
    rintro a ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨⟨r⁻¹, by rw [Real.rpow_neg (by norm_num), Rat.cast_inv, hr]⟩,
      ⟨s⁻¹, by rw [Real.rpow_neg (by norm_num), Rat.cast_inv, hs]⟩⟩

abbrev E := rationalExponents

lemma one_mem : (1 : ℝ) ∈ rationalExponents :=
  ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩⟩

abbrev unitExp : E := ⟨1, one_mem⟩

def base (i : Fin 2) : ℕ := if i = 0 then 2 else 3

lemma base_prime (i : Fin 2) : (base i).Prime := by fin_cases i <;> decide

lemma base_pos (i : Fin 2) : 0 < (base i : ℝ) := by
  exact_mod_cast (base_prime i).pos

lemma hasRat (i : Fin 2) (x : E) : HasRatPower (base i) x := by
  have h : HasRatPower 2 x ∧ HasRatPower 3 x := x.property
  fin_cases i
  · exact h.1
  · exact h.2

noncomputable def output (i : Fin 2) (x : E) : ℚ := (hasRat i x).choose

lemma output_spec (i : Fin 2) (x : E) :
    (base i : ℝ)^(x : ℝ) = (output i x : ℝ) :=
  (hasRat i x).choose_spec

lemma output_pos (i : Fin 2) (x : E) : 0 < output i x := by
  have h := Real.rpow_pos_of_pos (base_pos i) (x : ℝ)
  rw [output_spec] at h
  exact_mod_cast h

lemma output_add (i : Fin 2) (x y : E) :
    output i (x+y) = output i x * output i y := by
  apply (Rat.cast_injective (α := ℝ))
  simp only [← output_spec, Rat.cast_mul]
  change (base i : ℝ)^((x : ℝ)+(y : ℝ)) =
    (base i : ℝ)^(x : ℝ) * (base i : ℝ)^(y : ℝ)
  exact Real.rpow_add (base_pos i) _ _

lemma output_one (i : Fin 2) : output i unitExp = base i := by
  apply (Rat.cast_injective (α := ℝ))
  simp [← output_spec, unitExp]

noncomputable def valuation (i : Fin 2) (p : ℕ) [Fact p.Prime] : E →+ ℤ where
  toFun x := padicValRat p (output i x)
  map_zero' := by
    have h : output i (0 : E) = 1 := by
      apply (Rat.cast_injective (α := ℝ))
      simp [← output_spec]
    simp [h]
  map_add' x y := by
    rw [output_add, padicValRat.mul (output_pos _ _).ne' (output_pos _ _).ne']

lemma valuation_one (i : Fin 2) (p : ℕ) [Fact p.Prime] :
    valuation i p unitExp = if p = base i then 1 else 0 := by
  let : Fact (base i).Prime := ⟨base_prime i⟩
  exact (congrArg (padicValRat p) (output_one i)).trans (OMASixApplication.primeValue p (base i))

lemma output_alg (i : Fin 2) (x : E) :
    IsAlgebraic ℚ (Complex.exp (Complex.log (base i) * ((x : ℝ) : ℂ))) := by
  rw [← Complex.natCast_log, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos (base_pos i), output_spec, Complex.ofReal_ratCast]
  exact isAlgebraic_ratCast ℚ (output i x)

lemma logs_independent : LinearIndependent ℚ
    ![Complex.log 2, Complex.log 3] := by
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℝ) := by
    exact (Complex.natCast_log (n := 2)).symm
  have hlog3 : Complex.log (3 : ℂ) = (Real.log 3 : ℝ) := by
    exact (Complex.natCast_log (n := 3)).symm
  have hnz : Complex.log 2 ≠ 0 := by
    rw [hlog2]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  apply (LinearIndependent.pair_iff' hnz).mpr
  intro q h
  change q • Complex.log 2 = Complex.log 3 at h
  rw [hlog2, hlog3, Algebra.smul_def] at h
  have hq : (Real.log 3 : ℝ) = (q : ℝ) * Real.log 2 := by
    have e : (↑((q : ℝ) * Real.log 2) : ℂ) = ↑(Real.log 3) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ratCast]
      exact h
    exact Complex.ofReal_injective e.symm
  have hp : (2 : ℝ)^(q : ℝ) = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm, ← hq, Real.exp_log (by norm_num)]
  obtain ⟨n, hn⟩ := rational_exponent_nat ⟨q, rfl⟩ ⟨3, hp⟩
  rw [hn, Real.rpow_natCast] at hp
  have hn' : (2 : ℕ)^n = 3 := by exact_mod_cast hp
  cases n with
  | zero => simp at hn'
  | succ n =>
    rw [pow_succ] at hn'
    omega

theorem relation (x y : E) (hx : ¬ ∃ q : ℚ, (x : ℝ) = q) :
    ∃ a b c : ℤ, c ≠ 0 ∧ (c : ℝ)*(y : ℝ) = a + (b : ℝ)*(x : ℝ) := by
  have hdep : ¬ LinearIndependent ℚ ![(1 : ℂ), ((x : ℝ) : ℂ), ((y : ℝ) : ℂ)] := by
    intro hi
    obtain ⟨i, j, hij⟩ := DiazModulus.six_exponentials _ _ logs_independent hi
    apply hij
    fin_cases j
    · fin_cases i
      · simpa [base, unitExp] using output_alg 0 unitExp
      · simpa [base, unitExp] using output_alg 1 unitExp
    · fin_cases i
      · exact output_alg 0 x
      · exact output_alg 1 x
    · fin_cases i
      · exact output_alg 0 y
      · exact output_alg 1 y
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨f, hf, h⟩ := hdep
  have he := congrArg Complex.re hf
  simp [Fin.sum_univ_succ, zsmul_eq_mul] at he
  have hc : f 2 ≠ 0 := by
    intro h0
    have hlin : (f 0 : ℝ) + (f 1 : ℝ)*(x : ℝ) = 0 := by simp [h0] at he; linarith
    have hf1 : f 1 = 0 := by
      by_contra h1
      apply hx
      refine ⟨-(f 0 : ℚ)/(f 1 : ℚ), ?_⟩
      push_cast
      apply (eq_div_iff (by exact_mod_cast h1)).mpr
      linarith
    have hf0 : f 0 = 0 := by simpa [hf1] using hlin
    obtain ⟨i, hi⟩ := h
    fin_cases i <;> contradiction
  refine ⟨-f 0, -f 1, f 2, hc, ?_⟩
  push_cast
  linarith


lemma scale_eq {x y : E} {a b c : ℤ}
    (h : (c : ℝ)*(y : ℝ) = a + (b : ℝ)*(x : ℝ)) :
    c • y = a • unitExp + b • x := by
  apply Subtype.ext
  change c • (y : ℝ) = a • (1 : ℝ) + b • (x : ℝ)
  simpa only [zsmul_eq_mul, mul_one] using h

lemma valuation_relation (i : Fin 2) (p : ℕ) [Fact p.Prime] {x y : E} {a b c : ℤ}
    (h : c • y = a • unitExp + b • x) :
    c * valuation i p y = a * (if p = base i then 1 else 0) + b * valuation i p x := by
  simpa [zsmul_eq_mul, valuation_one] using
    congrArg (valuation i p) h

lemma rational_integer (x : E) (q : ℚ) (hx : (x : ℝ) = q) :
    ∃ a : ℤ, x = a • unitExp := by
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hlin : (q.den : ℝ)*(x : ℝ) = (q.num : ℝ) + (0 : ℝ)*(x : ℝ) := by
    rw [hx, Rat.cast_def, zero_mul, add_zero, mul_div_cancel₀ _ hden]
  have hv := valuation_relation 0 2 (scale_eq (x := x) (c := (q.den : ℤ)) (a := q.num) (b := 0)
    (by simpa using hlin))
  have hi : (q.den : ℤ)*valuation 0 2 x = q.num := by
    simpa [base] using hv
  have hir : (q.den : ℝ)*(valuation 0 2 x : ℝ) = q.num := by exact_mod_cast hi
  refine ⟨valuation 0 2 x, Subtype.ext ?_⟩
  change (x : ℝ) = valuation 0 2 x • (1 : ℝ)
  rw [zsmul_eq_mul, mul_one]
  apply mul_left_cancel₀ hden
  linarith

lemma nat_output_value {i : Fin 2} {x : E} {n : ℕ}
    (h : (base i : ℝ)^(x : ℝ) = n) : output i x = n := by
  apply (Rat.cast_injective (α := ℝ))
  simpa [← output_spec] using h

lemma valuation_nonneg {i : Fin 2} (p : ℕ) [Fact p.Prime] (x : E)
    (h : HasNatPower (base i) x) : 0 ≤ valuation i p x := by
  obtain ⟨n, hn⟩ := h
  change 0 ≤ padicValRat p (output i x)
  rw [nat_output_value hn]
  exact zero_le_padicValRat_of_nat _

lemma has_nat_of_nonneg_valuations (i : Fin 2) (x : E)
    (h : ∀ p, ∀ [Fact p.Prime], 0 ≤ valuation i p x) :
    HasNatPower (base i) x := by
  let r := output i x
  have hr : 0 < r := output_pos i x
  have hd : r.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    let : Fact p.Prime := ⟨hp⟩
    have hpn : ¬ p ∣ r.num.natAbs := by
      intro hpn
      exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpn hpd)
    have hl := one_le_padicValNat_of_dvd r.den_nz hpd
    have hv := h p
    change 0 ≤ padicValRat p r at hv
    rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hpn] at hv
    omega
  have hn : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.le)
  refine ⟨r.num.toNat, (output_spec i x).trans ?_⟩
  have he := Rat.coe_int_num_of_den_eq_one hd
  exact_mod_cast he.symm.trans (by exact_mod_cast hn.symm : (r.num : ℚ) = (r.num.toNat : ℚ))

lemma exists_positive_off_base (x : E) (hx : HasNatPower 2 x)
    (hxi : ¬ ∃ n : ℕ, (x : ℝ) = n) :
    ∃ (p : ℕ) (hp : p.Prime), p ≠ 2 ∧ 0 < @valuation 0 p ⟨hp⟩ x := by
  obtain ⟨m, hm⟩ := hx
  have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (x : ℝ)
  change 0 < ((2 : ℕ) : ℝ)^(x : ℝ) at hpos
  rw [hm] at hpos
  have hm0 : m ≠ 0 := by exact_mod_cast hpos.ne'
  by_contra hh
  have hh' : ∀ p, p.Prime → p ≠ 2 → m.factorization p = 0 := by
    intro p hp hp2
    let : Fact p.Prime := ⟨hp⟩
    have hv : valuation 0 p x = m.factorization p := by
      change padicValRat p (output 0 x) = _
      rw [nat_output_value (i := 0) hm, padicValRat.of_nat, Nat.factorization_def m hp]
    by_contra h
    apply hh
    exact ⟨p, hp, hp2, by omega⟩
  have hsingle : m.factorization = Finsupp.single 2 (m.factorization 2) := by
    ext p
    by_cases hp : p = 2
    · subst p
      simp
    simp only [Finsupp.single_eq_of_ne hp]
    by_cases hprime : p.Prime
    · exact hh' p hprime hp
    · exact Nat.factorization_eq_zero_of_not_prime m hprime
  have hpow := Nat.eq_pow_of_factorization_eq_single hm0 hsingle
  apply hxi
  refine ⟨m.factorization 2, (Real.strictMono_rpow_of_base_gt_one
    (by norm_num : (1 : ℝ)<2)).injective ?_⟩
  change (2 : ℝ)^(x : ℝ) = (m : ℝ) at hm
  rw [hm, Real.rpow_natCast]
  exact_mod_cast hpow


lemma positive_generator (f : E →+ ℤ) {x : E} (hx : 0 < f x) :
    ∃ β : E, 0 < f β ∧ ∀ y : E, ∃ b : ℤ, f y = b * f β := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := f.range)
  obtain ⟨β, hβ⟩ := g.property
  have divides_all (y : E) : ∃ b : ℤ, f y = b * f β := by
    obtain ⟨b, hb⟩ := hg ⟨f y, ⟨y, rfl⟩⟩
    have e := congrArg Subtype.val hb
    change b • (g : ℤ) = f y at e
    exact ⟨b, by simpa [← hβ, zsmul_eq_mul] using e.symm⟩
  have hβne : f β ≠ 0 := by
    intro hz
    obtain ⟨b, hb⟩ := divides_all x
    simp [hz] at hb
    omega
  by_cases hpos : 0 < f β
  · exact ⟨β, hpos, divides_all⟩
  · refine ⟨-β, by rw [map_neg]; omega, fun y => ?_⟩
    obtain ⟨b, hb⟩ := divides_all y
    exact ⟨-b, by simpa using hb⟩

lemma zero_off_base_is_integer (x y : E) (hx : ¬ ∃ q : ℚ, (x : ℝ) = q)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hpos : 0 < valuation 0 p x)
    (hy : valuation 0 p y = 0) : ∃ a : ℤ, y = a • unitExp := by
  obtain ⟨a, b, c, hc, h⟩ := relation x y hx
  have hv := valuation_relation 0 p (scale_eq h)
  have he : b * valuation 0 p x = 0 := by simpa [base, hp, hy, eq_comm] using hv
  have hb : b = 0 := (mul_eq_zero.mp he).resolve_right (ne_of_gt hpos)
  apply rational_integer y ((a : ℚ)/(c : ℚ))
  push_cast
  apply (eq_div_iff (by exact_mod_cast hc)).mpr
  simp [hb] at h
  simpa [mul_comm] using h

lemma group_coordinates (f : E →+ ℤ) (β : E)
    (hdiv : ∀ y : E, ∃ b : ℤ, f y = b * f β)
    (hker : ∀ y : E, f y = 0 → ∃ a : ℤ, y = a • unitExp) (y : E) :
    ∃ a b : ℤ, y = a • unitExp + b • β := by
  obtain ⟨b, hb⟩ := hdiv y
  have hz : f (y-b • β) = 0 := by
    simp [map_sub, map_zsmul, hb]
  obtain ⟨a, ha⟩ := hker _ hz
  exact ⟨a,b,sub_eq_iff_eq_add.mp ha⟩

lemma integer_outputs_add {x y : ℝ} (hx : NaturalExponents x) (hy : NaturalExponents y) :
    NaturalExponents (x+y) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hx
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hy
  exact ⟨⟨m*r, by rw [Real.rpow_add (by norm_num), hm, hr, Nat.cast_mul]⟩,
    ⟨n*s, by rw [Real.rpow_add (by norm_num), hn, hs, Nat.cast_mul]⟩⟩

lemma integer_outputs_nsmul {x : ℝ} (h : NaturalExponents x) (n : ℕ) :
    NaturalExponents (n • x) := by
  induction n with
  | zero => exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
  | succ n ih =>
    rw [succ_nsmul]
    exact integer_outputs_add ih h

lemma coordinates_unique (f : E →+ ℤ) {α : E} (hu : f unitExp = 0) (hα : f α ≠ 0)
    {a b c d : ℤ} (h : a • unitExp + b • α = c • unitExp + d • α) :
    a = c ∧ b = d := by
  have hb : b = d := by
    have e : b*f α = d*f α := by
      simpa [hu, zsmul_eq_mul] using congrArg f h
    exact mul_right_cancel₀ hα e
  have h' : a • unitExp = c • unitExp := by
    rw [hb] at h
    exact add_right_cancel h
  have hc := congrArg Subtype.val h'
  change a • (1 : ℝ) = c • (1 : ℝ) at hc
  have hn : (a : ℝ) = c := by simpa [zsmul_eq_mul] using hc
  exact ⟨by exact_mod_cast hn, hb⟩


lemma natural_at (i : Fin 2) {x : ℝ} (h : NaturalExponents x) :
    HasNatPower (base i) x := by
  fin_cases i
  · exact h.1
  · exact h.2

lemma real_coordinates {y α : E} {a b : ℤ} (h : y = a • unitExp + b • α) :
    (y : ℝ) = a + (b : ℝ)*(α : ℝ) := by
  rw [h]
  change a • (1 : ℝ) + b • (α : ℝ) = _
  simp [zsmul_eq_mul]

/-- The rational-output exponents form a lattice of rank two if a noninteger
integer-output exponent exists. Its integer-output part is the free additive
monoid generated by 1 and a positive irrational exponent. -/
theorem solution_monoid {x : ℝ} (hx : NaturalExponents x)
    (hxi : ¬ ∃ n : ℕ, x = n) :
    ∃ α : ℝ, 0 < α ∧ (¬ ∃ q : ℚ, α = q) ∧
      (∀ y : ℝ, y ∈ rationalExponents ↔ ∃ a b : ℤ, y = a + (b : ℝ)*α) ∧
      (∀ y : ℝ, NaturalExponents y ↔ ∃ a b : ℕ, y = a + (b : ℝ)*α) ∧
      (∀ a b c d : ℤ, (a : ℝ)+(b : ℝ)*α = c+(d : ℝ)*α → a = c ∧ b = d) := by
  let X : E := ⟨x, ⟨rat_of_nat_power hx.1, rat_of_nat_power hx.2⟩⟩
  have hX : ¬ ∃ q : ℚ, (X : ℝ) = q := fun h => hxi (rational_exponent_nat h hx.1)
  obtain ⟨p, hp, hp2, hpos⟩ := exists_positive_off_base X hx.1 hxi
  let : Fact p.Prime := ⟨hp⟩
  let f := valuation 0 p
  have hu : f unitExp = 0 := by simp [f, valuation_one, base, hp2]
  have hker : ∀ y : E, f y = 0 → ∃ a : ℤ, y = a • unitExp :=
    fun y => zero_off_base_is_integer X y hX p hp2 hpos
  obtain ⟨β, hβ, hdiv⟩ := positive_generator f hpos
  obtain ⟨a, b, hab⟩ := group_coordinates f β hdiv hker X
  have hb : 0 < b := by
    have hb' : f X = b * f β := by
      simpa [hu, zsmul_eq_mul] using congrArg f hab
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hβ.le
    change 0 < f X at hpos
    omega
  let v2 := valuation 0 2 β
  let v3 := valuation 1 3 β
  let k := -min v2 v3
  let α : E := k • unitExp + β
  have hαf : f α = f β := by simp [α, hu]
  have hv2 : valuation 0 2 α = v2+k := by
    simp [α, v2, valuation_one, base, add_comm]
  have hv3 : valuation 1 3 α = v3+k := by
    simp [α, v3, valuation_one, base, add_comm]
  have h2 : 0 ≤ valuation 0 2 α := by
    rw [hv2]
    dsimp [k]
    omega
  have h3 : 0 ≤ valuation 1 3 α := by
    rw [hv3]
    dsimp [k]
    omega
  have hz : valuation 0 2 α = 0 ∨ valuation 1 3 α = 0 := by
    rw [hv2, hv3]
    dsimp [k]
    omega
  have good (i : Fin 2) : HasNatPower (base i) α := by
    apply has_nat_of_nonneg_valuations
    intro q hq
    by_cases eq : q = base i
    · subst q
      fin_cases i
      · exact h2
      · exact h3
    have hqUnit : valuation i q unitExp = 0 := by simp [valuation_one, eq]
    have hqX : valuation i q X = b * valuation i q β := by
      simpa [hqUnit, zsmul_eq_mul] using congrArg (valuation i q) hab
    have hq0 := valuation_nonneg q X (natural_at i hx)
    have hqβ : 0 ≤ valuation i q β := by
      by_contra! h
      have hn := mul_neg_of_pos_of_neg hb h
      omega
    simpa [α, hqUnit] using hqβ
  have hαN : NaturalExponents α := ⟨good 0, good 1⟩
  have hαI : ¬ ∃ q : ℚ, (α : ℝ) = q := by
    rintro ⟨q, hq⟩
    obtain ⟨z, hz'⟩ := rational_integer α q hq
    have e : f α = 0 := by simp [hz', hu]
    rw [hαf] at e
    omega
  have hαpos : 0 < (α : ℝ) := by
    by_contra! hn
    have hn' : (α : ℝ) < 0 := lt_of_le_of_ne hn (fun h => hαI ⟨0, by simpa using h⟩)
    obtain ⟨m, hm⟩ := hαN.1
    have hbot := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (α : ℝ)
    have htop := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ)<2) hn'
    change (2 : ℝ)^(α : ℝ) = m at hm
    rw [hm] at hbot htop
    have hmn : 0 < m := by exact_mod_cast hbot
    have hm1 : m < 1 := by exact_mod_cast htop
    omega
  have hrepr : ∀ y : E, ∃ a b : ℤ, y = a • unitExp + b • α := by
    apply group_coordinates f α _ hker
    simpa [hαf] using hdiv
  refine ⟨α, hαpos, hαI, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      let Y : E := ⟨y, hy⟩
      obtain ⟨a, b, hab⟩ := hrepr Y
      exact ⟨a, b, real_coordinates hab⟩
    · rintro ⟨a, b, rfl⟩
      have e : ((a • unitExp + b • α : E) : ℝ) = (a : ℝ) + (b : ℝ)*(α : ℝ) :=
        real_coordinates rfl
      exact e ▸ (a • unitExp + b • α).property
  · intro y
    constructor
    · intro hy
      let Y : E := ⟨y, ⟨rat_of_nat_power hy.1, rat_of_nat_power hy.2⟩⟩
      obtain ⟨a, b, hab⟩ := hrepr Y
      have hfy : f Y = b * f α := by simpa [hu, zsmul_eq_mul] using congrArg f hab
      have hfb : 0 ≤ f Y := valuation_nonneg p Y hy.1
      have hb : 0 ≤ b := by
        by_contra! h
        have hαpos' : 0 < f α := hαf ▸ hβ
        have hn := mul_neg_of_neg_of_pos h hαpos'
        omega
      have ha : 0 ≤ a := by
        rcases hz with h | h
        · have e : valuation 0 2 Y = a := by
            simpa [h, valuation_one, base, zsmul_eq_mul] using congrArg (valuation 0 2) hab
          exact e ▸ valuation_nonneg 2 Y hy.1
        · have e : valuation 1 3 Y = a := by
            simpa [h, valuation_one, base, zsmul_eq_mul] using congrArg (valuation 1 3) hab
          exact e ▸ valuation_nonneg 3 Y hy.2
      refine ⟨a.toNat, b.toNat, ?_⟩
      have e := real_coordinates hab
      have ea : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
      have eb : (b.toNat : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hb
      simpa only [ea, eb] using e
    · rintro ⟨a, b, rfl⟩
      have hOne : NaturalExponents 1 := ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩⟩
      simpa [nsmul_eq_mul] using
        integer_outputs_add (integer_outputs_nsmul hOne a) (integer_outputs_nsmul hαN b)
  · intro a b c d he
    have e : a • unitExp + b • α = c • unitExp + d • α := by
      apply Subtype.ext
      change a • (1 : ℝ) + b • (α : ℝ) = c • (1 : ℝ) + d • (α : ℝ)
      simpa [zsmul_eq_mul] using he
    exact coordinates_unique f hu (hαf.trans_ne hβ.ne') e

/-- The second generator is the least noninteger solution. -/
theorem least_noninteger_solution {x : ℝ} (hx : NaturalExponents x)
    (hxi : ¬ ∃ n : ℕ, x = n) :
    ∃ α : ℝ, NaturalExponents α ∧ (¬ ∃ q : ℚ, α = q) ∧
      ∀ y, NaturalExponents y → (¬ ∃ n : ℕ, y = n) → α ≤ y := by
  obtain ⟨α, hpos, hα, _, hN, _⟩ := solution_monoid hx hxi
  refine ⟨α, (hN α).2 ⟨0, 1, by simp⟩, hα, ?_⟩
  intro y hy hyi
  obtain ⟨a, b, hab⟩ := (hN y).1 hy
  have hb : (1 : ℝ) ≤ b := by
    by_contra! h
    have e : b = 0 := by
      have hb' : b < 1 := by exact_mod_cast h
      omega
    exact hyi ⟨a, by simpa [e] using hab⟩
  rw [hab]
  linarith [mul_le_mul_of_nonneg_right hb hpos.le, Nat.cast_nonneg (α := ℝ) a]

end TwoBases

#print axioms TwoBases.solution_monoid
#print axioms TwoBases.least_noninteger_solution
