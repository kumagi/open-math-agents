import CloseLogCertificate

/-! A validated table reduces the residual logarithm to three terms. -/

namespace TwoBasesClose

set_option maxHeartbeats 700000

def gridScore (table : Array ℕ) (j : ℕ) : ℕ := table[j-16]?.getD 0

def checkGrid (table : Array ℕ) : Bool :=
  (List.range 16).all (fun i => gridScore table (16+i) == smallScore (16+i) 16)

theorem grid_eq {table : Array ℕ} (hg : checkGrid table = true) {j : ℕ}
    (hj : 16 ≤ j) (hj' : j < 32) : gridScore table j = smallScore j 16 := by
  have hk : j-16 < 16 := by omega
  have htest := List.all_eq_true.mp hg (j-16) (List.mem_range.mpr hk)
  change (gridScore table (16+(j-16)) == smallScore (16+(j-16)) 16) = true at htest
  rw [show 16+(j-16) = j by omega] at htest
  exact beq_iff_eq.mp htest

def logTwoScore : ℕ := 235865763225513294137944142764154484362

private theorem logTwoScore_eq : logTwoScore = smallScore 2 1 := by
  decide +kernel

def closeGrid : Array ℕ := #[0, 20629489805383211981841882725542885518, 40079490156287452793155941028478195024, 58477612182975000213432619324857087466, 75931815804343184391506054410983916680, 92534248350378670093033413010462048814, 108364189379819075341293841424334000196, 123490340361229994020203365888201450902, 137972626690900373465550041896316339692, 151863631608686368783012108821967833360, 165209748712812112248363405789911014612, 178052116847187826258705982924794534730, 190427384884991590765427513878300193478, 202368342248750201110067636447317192182, 213904442495243557857056096307300256374, 225062241016369099520457096561691633562]

theorem closeGrid_ok : checkGrid closeGrid = true := by
  decide +kernel

def fastLower (table : Array ℕ) (m : ℕ) : ℕ :=
  let k := m.log2
  let base := 2^k
  let u := 16*m
  let j := u/base
  k*logTwoScore + gridScore table j + seriesScore u (j*base) 13

def fastUpper (table : Array ℕ) (m : ℕ) : ℕ := fastLower table m + 85*m.log2 + 112

theorem fast_bounds {table : Array ℕ} (hg : checkGrid table = true) {m : ℕ} (hm : 0 < m) :
    (fastLower table m : ℝ) ≤ (scale : ℝ)*Real.log m ∧
    (scale : ℝ)*Real.log m ≤ (fastUpper table m : ℝ) := by
  let k := m.log2
  let base : ℕ := 2^k
  let u := 16*m
  let j := u/base
  let v := j*base
  have hb : 0 < base := by dsimp [base]; positivity
  have hbM : base ≤ m := Nat.log2_self_le hm.ne'
  have hmB : m < 2*base := by
    have h := Nat.lt_log2_self (n := m)
    rw [pow_succ, mul_comm] at h
    exact h
  have hj : 16 ≤ j := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left 16 hbM)
  have hj' : j < 32 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    dsimp [u]
    have he := Nat.mul_lt_mul_of_pos_left hmB (by decide : 0 < 16)
    have eq : 16*(2*base) = 32*base := by omega
    rwa [eq] at he
  have huv : v ≤ u := Nat.div_mul_le_self u base
  have hdiff : u < v+base := by
    have hh := Nat.lt_mul_div_succ u hb
    rwa [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at hh
  have hv : 0 < v := Nat.mul_pos (by omega) hb
  have hV : 16*base ≤ v := Nat.mul_le_mul_right base hj
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hur : (0 : ℝ) < u := by exact_mod_cast (hv.trans_le huv)
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hbr : (0 : ℝ) < base := by exact_mod_cast hb
  have rho : ((u : ℝ)-v)/(u+v) ≤ 1/32 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have e1 : (v : ℝ) ≤ u := by exact_mod_cast huv
    have e2 : (u : ℝ) < (v : ℝ)+base := by exact_mod_cast hdiff
    have e3 : (16 : ℝ)*(base : ℝ) ≤ v := by exact_mod_cast hV
    linarith
  have hres := series_bounds hv huv 13 (rho := 1/32) (by norm_num) rho (by norm_num [scale])
  have hgrid := small_bounds (u := j) (v := 16) (by decide) hj (by omega)
  have hklog := small_bounds (u := 2) (v := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one] at hklog
  have hmul : ((j : ℝ)/16)*((u : ℝ)/v) = (m : ℝ)/base := by
    simp only [u, v, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hjr.ne', hbr.ne']
  have hparts : Real.log ((m : ℝ)/base) =
      Real.log ((j : ℝ)/16)+Real.log ((u : ℝ)/v) := by
    rw [← Real.log_mul (by positivity) (by positivity), hmul]
  have hfull : Real.log m =
      (k : ℝ)*Real.log 2+Real.log ((j : ℝ)/16)+Real.log ((u : ℝ)/v) := by
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.log_div hp.ne' hbr.ne'] at hparts
    have hbLog : Real.log (base : ℝ) = (k : ℝ)*Real.log 2 := by
      simp [base, Nat.cast_pow, Real.log_pow]
    rw [hbLog] at hparts
    exact (sub_eq_iff_eq_add.mp hparts).trans (by ring)
  have hgridEq := grid_eq hg hj hj'
  have hcalc : (fastLower table m : ℝ) =
      (k : ℝ)*smallScore 2 1+(smallScore j 16 : ℝ)+seriesScore u v 13 := by
    simp only [fastLower, logTwoScore_eq, Nat.cast_add, Nat.cast_mul]
    change (k : ℝ)*smallScore 2 1+(gridScore table j : ℝ)+seriesScore u v 13 = _
    rw [hgridEq]
  have total : (scale : ℝ)*Real.log m =
      (k : ℝ)*((scale : ℝ)*Real.log 2)
      + (scale : ℝ)*Real.log ((j : ℝ)/16) + (scale : ℝ)*Real.log ((u : ℝ)/v) := by
    rw [hfull]
    ring
  constructor
  · rw [hcalc, total]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hklog.1 (Nat.cast_nonneg k))
      hgrid.1) hres.1
  · rw [total]
    calc
      _ ≤ (k : ℝ)*((smallScore 2 1 : ℝ)+85)
          + ((smallScore j 16 : ℝ)+85) + ((seriesScore u v 13 : ℝ)+2*13+1) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hklog.2 (Nat.cast_nonneg k))
          hgrid.2) hres.2
      _ = (fastUpper table m : ℝ) := by
        simp only [fastUpper, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcalc]
        change _ = (k : ℝ)*smallScore 2 1+(smallScore j 16 : ℝ)+seriesScore u v 13+85*k+112
        ring

theorem close_fast_bounds {n : ℕ} (hn : 0 < n) :
    (fastLower closeGrid n : ℝ) ≤ (scale : ℝ)*Real.log n ∧
    (scale : ℝ)*Real.log n ≤ (fastUpper closeGrid n : ℝ) :=
  fast_bounds closeGrid_ok hn

end TwoBasesClose

#print axioms TwoBasesClose.fast_bounds

#print axioms TwoBasesClose.close_fast_bounds
