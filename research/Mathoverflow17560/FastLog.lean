import LogCertificate

/-! A validated packed table reduces the residual logarithm to three terms. -/

namespace TwoBases

set_option maxHeartbeats 700000

def gridScore (table : ℕ) (j : ℕ) : ℕ := (table >>> (64*(j-1024))) % scale

def checkGrid (table : ℕ) : Bool :=
  (List.range 1024).all (fun i => gridScore table (1024+i) == smallScore (1024+i) 1024)

theorem grid_eq {table : ℕ} (hg : checkGrid table = true) {j : ℕ}
    (hj : 1024 ≤ j) (hj' : j < 2048) : gridScore table j = smallScore j 1024 := by
  have hk : j-1024 < 1024 := by omega
  have htest := List.all_eq_true.mp hg (j-1024) (List.mem_range.mpr hk)
  change (gridScore table (1024+(j-1024)) == smallScore (1024+(j-1024)) 1024) = true at htest
  rw [show 1024+(j-1024) = j by omega] at htest
  exact beq_iff_eq.mp htest

def logTwoScore : ℕ := 12786308645202655646

theorem logTwoScore_eq : logTwoScore = smallScore 2 1 := by decide +kernel

def fastLower (table : ℕ) (m : ℕ) : ℕ :=
  let k := m.log2
  let base := 2^k
  let u := 1024*m
  let j := u/base
  k*logTwoScore + gridScore table j + seriesScore u (j*base) 3

def fastUpper (table : ℕ) (m : ℕ) : ℕ := fastLower table m + 49*m.log2 + 56

theorem fast_bounds {table : ℕ} (hg : checkGrid table = true) {m : ℕ} (hm : 0 < m) :
    (fastLower table m : ℝ) ≤ (scale : ℝ)*Real.log m ∧
    (scale : ℝ)*Real.log m ≤ (fastUpper table m : ℝ) := by
  let k := m.log2
  let base : ℕ := 2^k
  let u := 1024*m
  let j := u/base
  let v := j*base
  have hb : 0 < base := by dsimp [base]; positivity
  have hbM : base ≤ m := Nat.log2_self_le hm.ne'
  have hmB : m < 2*base := by
    have h := Nat.lt_log2_self (n := m)
    rw [pow_succ, mul_comm] at h
    exact h
  have hj : 1024 ≤ j := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left 1024 hbM)
  have hj' : j < 2048 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    dsimp [u]
    have he := Nat.mul_lt_mul_of_pos_left hmB (by decide : 0 < 1024)
    have eq : 1024*(2*base) = 2048*base := by omega
    rwa [eq] at he
  have huv : v ≤ u := Nat.div_mul_le_self u base
  have hdiff : u < v+base := by
    have hh := Nat.lt_mul_div_succ u hb
    rwa [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at hh
  have hv : 0 < v := Nat.mul_pos (by omega) hb
  have hV : 1024*base ≤ v := Nat.mul_le_mul_right base hj
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hur : (0 : ℝ) < u := by exact_mod_cast (hv.trans_le huv)
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hbr : (0 : ℝ) < base := by exact_mod_cast hb
  have rho : ((u : ℝ)-v)/(u+v) ≤ 1/2048 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have e1 : (v : ℝ) ≤ u := by exact_mod_cast huv
    have e2 : (u : ℝ) < (v : ℝ)+base := by exact_mod_cast hdiff
    have e3 : (1024 : ℝ)*(base : ℝ) ≤ v := by exact_mod_cast hV
    linarith
  have hres := series_bounds hv huv 3 (rho := 1/2048) (by norm_num) rho (by norm_num [scale])
  have hgrid := small_bounds (u := j) (v := 1024) (by decide) hj (by omega)
  have hklog := small_bounds (u := 2) (v := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one] at hklog
  have hmul : ((j : ℝ)/1024)*((u : ℝ)/v) = (m : ℝ)/base := by
    simp only [u, v, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hjr.ne', hbr.ne']
  have hparts : Real.log ((m : ℝ)/base) =
      Real.log ((j : ℝ)/1024)+Real.log ((u : ℝ)/v) := by
    rw [← Real.log_mul (by positivity) (by positivity), hmul]
  have hfull : Real.log m =
      (k : ℝ)*Real.log 2+Real.log ((j : ℝ)/1024)+Real.log ((u : ℝ)/v) := by
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.log_div hp.ne' hbr.ne'] at hparts
    have hbLog : Real.log (base : ℝ) = (k : ℝ)*Real.log 2 := by
      simp [base, Nat.cast_pow, Real.log_pow]
    rw [hbLog] at hparts
    exact (sub_eq_iff_eq_add.mp hparts).trans (by ring)
  have hgridEq := grid_eq hg hj hj'
  have hcalc : (fastLower table m : ℝ) =
      (k : ℝ)*smallScore 2 1+(smallScore j 1024 : ℝ)+seriesScore u v 3 := by
    simp only [fastLower, Nat.cast_add, Nat.cast_mul]
    change (k : ℝ)*logTwoScore+(gridScore table j : ℝ)+seriesScore u v 3 = _
    rw [logTwoScore_eq, hgridEq]
  have total : (scale : ℝ)*Real.log m =
      (k : ℝ)*((scale : ℝ)*Real.log 2)
      + (scale : ℝ)*Real.log ((j : ℝ)/1024) + (scale : ℝ)*Real.log ((u : ℝ)/v) := by
    rw [hfull]
    ring
  constructor
  · rw [hcalc, total]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hklog.1 (Nat.cast_nonneg k))
      hgrid.1) hres.1
  · rw [total]
    calc
      _ ≤ (k : ℝ)*((smallScore 2 1 : ℝ)+49)
          + ((smallScore j 1024 : ℝ)+49) + ((seriesScore u v 3 : ℝ)+2*3+1) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hklog.2 (Nat.cast_nonneg k))
          hgrid.2) hres.2
      _ = (fastUpper table m : ℝ) := by
        simp only [fastUpper, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcalc]
        change _ = (k : ℝ)*smallScore 2 1+(smallScore j 1024 : ℝ)+seriesScore u v 3+49*k+56
        ring

end TwoBases

#print axioms TwoBases.fast_bounds
