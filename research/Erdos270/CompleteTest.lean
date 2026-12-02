import ModularTail

/-! Completeness of the finite certificate for each proposed denominator.
When the scaled sum is not an integer, every sufficiently long prefix
eventually certifies this fact. -/
namespace Erdos270Modular
open Filter Finset Plateau270

private lemma denominator_growth (f : ℕ → ℕ) (ht : Tendsto f atTop atTop) :
    Tendsto (fun n => (nextDen f n:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b,
    (tendsto_add_atTop_nat 1).eventually (tendsto_atTop.mp ht 2)] with n hb hn
  change 2 ≤ f (n+1) at hn
  have hm : Monotone (P n) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [psucc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h := hm (show 1 ≤ f (n+1)-1 by omega)
  have hone : P n 1 = n+2 := by rw [show 1=0+1 by rfl,psucc]; simp [P]
  rw [hone] at h
  exact hb.trans ((show n ≤ P n (f (n+1)-1) by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))

/-- Completeness holds eventually, including for non-reduced candidate
denominators and for arbitrarily slowly growing orders. -/
theorem eventually_certifies {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    {q : ℕ} (hnon : ∀ z : ℤ, (q:ℝ)*Erdos270.series f ≠ z) :
    ∀ᶠ n in atTop, certificate q f n := by
  let X := (q:ℝ)*Erdos270.series f
  let m : ℤ := ⌊X⌋
  have hlo : (m:ℝ)<X := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hnon m))
  have hhi : X<(m:ℝ)+1 := Int.lt_floor_add_one _
  have ho := (tendsto_add_atTop_nat 1).eventually (tendsto_atTop.mp ht 2)
  obtain ⟨a,ha⟩ := ho.exists
  have hs := (tail_bounds f hf ha).1
  let s := fun n : ℕ => (q:ℝ)*∑ i ∈ range n, term i (f (i+1))
  have hsum : Tendsto s atTop (nhds X) := by
    dsimp only [s,X]
    rw [series_eq]
    exact tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat
  have hsmall : Tendsto (fun n => (q:ℝ)/(nextDen f n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (denominator_growth f ht)
  have hcomb := hsum.add hsmall
  rw [add_zero] at hcomb
  filter_upwards [ho,hsum.eventually_const_lt hlo,hcomb.eventually_lt_const hhi] with n hn hl hu
  refine ⟨hn,?_⟩
  let D := denominator f n
  let A := q*numerator f n
  let v := A/D
  have hd : (0:ℝ)<D := by exact_mod_cast denom_pos f n
  have he : (0:ℝ)<nextDen f n := by exact_mod_cast Nat.mul_pos (by omega : 0<f (n+1)-1) (ppos _ _)
  have hA : (A:ℝ)=s n*D := by dsimp only [A,s,D]; rw [Nat.cast_mul,numerator_eq f hf]; ring
  have hgap : (A:ℝ)+(gap q f n:ℝ) = ((v:ℝ)+1)*D := by exact_mod_cast gap_identity q f n
  have hv : s n < (v:ℝ)+1 := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [← hA,← hgap]
    have hp : 0<gap q f n := Nat.sub_pos_of_lt (Nat.mod_lt _ (denom_pos f n))
    have hp' : (0:ℝ)<gap q f n := by exact_mod_cast hp
    linarith
  have hmv : (m:ℝ)<(v:ℝ)+1 := hl.trans hv
  have hmv' : m<(v:ℤ)+1 := by exact_mod_cast hmv
  have hmv'' : (m:ℝ) ≤ v := by exact_mod_cast (by omega : m≤(v:ℤ))
  change s n+(q:ℝ)/(nextDen f n) < (m:ℝ)+1 at hu
  have hwith : s n+(q:ℝ)/(nextDen f n) < (v:ℝ)+1 := by linarith
  have hmult := mul_lt_mul_of_pos_right hwith hd
  have hqD : ((q:ℝ)/(nextDen f n))*D < gap q f n := by linarith only [hmult,hA,hgap]
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at hqD
  exact_mod_cast hqD

theorem certificate_iff {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    {q : ℕ} (hq : 0<q) :
    (∃ n, certificate q f n) ↔ ∀ z : ℤ, (q:ℝ)*Erdos270.series f ≠ z := by
  exact ⟨fun ⟨_,h⟩ => excludes_integer hf hq h, fun h => (eventually_certifies hf ht h).exists⟩

#print axioms eventually_certifies
#print axioms certificate_iff
end Erdos270Modular
