import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
For bounded support cardinality, the odd abundance factors belong to
a compact set of products missing 2. The balance then bounds the
binary exponent. This isolates the unbounded-support case of the
fixed-core fork problem.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R1

open Finset Filter
open scoped Topology

private noncomputable def oddsFactor (n : ℕ) : ℝ := 1+1/(n:ℝ)

private noncomputable def oddFactors : Set ℝ :=
  insert 1 (Set.range (fun n : ℕ => oddsFactor (2*n+3)))

private noncomputable def products : ℕ → Set ℝ
  | 0 => {1}
  | k+1 => (fun xy : ℝ × ℝ => xy.1*xy.2) '' (oddFactors ×ˢ products k)

private theorem factor_one : (1:ℝ)∈oddFactors := Set.mem_insert _ _

private theorem factor_mem (m : ℕ) (odd : Odd m) (large : 3 ≤ m) :
    oddsFactor m∈oddFactors := by
  obtain ⟨n,eq⟩ := odd
  exact Set.mem_insert_of_mem _ ⟨n-1,congrArg oddsFactor (by omega)⟩

private theorem factor_cases {x : ℝ} (h : x∈oddFactors) :
    x=1 ∨ ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ x=oddsFactor m := by
  rcases Set.mem_insert_iff.mp h with one | ⟨n,rfl⟩
  · exact Or.inl one
  · exact Or.inr ⟨2*n+3,⟨n+1,by omega⟩,by omega,rfl⟩

private theorem product_insert {k : ℕ} {x y : ℝ} (hx : x∈oddFactors) (hy : y∈products k) :
    x*y∈products (k+1) := ⟨(x,y),⟨hx,hy⟩,rfl⟩

private theorem products_mono : Monotone products := by
  apply monotone_nat_of_le_succ
  intro n y hy
  simpa only [one_mul] using product_insert factor_one hy

private theorem product_product {s t : ℕ} {x y : ℝ} (hx : x∈products s) (hy : y∈products t) :
    x*y∈products (s+t) := by
  induction s generalizing x with
  | zero =>
    have e : x=1 := hx
    simpa only [e,one_mul,zero_add] using hy
  | succ s ih =>
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hx
    simpa only [Nat.succ_add,mul_assoc] using product_insert ha (ih hb)

private theorem finset_product_mem {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ i∈S, f i∈oddFactors) : (∏ i∈S, f i)∈products S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [products]
  | insert x S fresh ih =>
    rw [card_insert_of_notMem fresh,prod_insert fresh]
    exact product_insert (hf x (mem_insert_self _ _)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private theorem compact_factors : IsCompact oddFactors := by
  have growth : Tendsto (fun n : ℕ => 2*n+3) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n≤2*n+3; omega) tendsto_id
  have castGrowth : Tendsto (fun n : ℕ => ((2*n+3 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp growth
  have vanish : Tendsto (fun n : ℕ => (((2*n+3 : ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp castGrowth
  have lim : Tendsto (fun n : ℕ => oddsFactor (2*n+3)) atTop (𝓝 1) := by
    simpa [oddsFactor,one_div] using tendsto_const_nhds.add vanish
  exact lim.isCompact_insert_range

private theorem compact_products (n : ℕ) : IsCompact (products n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact (compact_factors.prod ih).image (continuous_fst.mul continuous_snd)

private theorem factor_fraction {m : ℕ} (pos : 0 < m) :
    oddsFactor m = ((m+1:ℕ):ℝ)/m := by
  have nonzero : (m:ℝ)≠0 := by exact_mod_cast pos.ne'
  dsimp [oddsFactor]
  push_cast
  field_simp

private theorem factor_even {m : ℕ} (odd : Odd m) : 2∣m+1 := by
  obtain ⟨n,eq⟩ := odd
  exact ⟨n+1,by omega⟩

private theorem product_shape {n : ℕ} {x : ℝ} (hx : x∈products n) :
    x=1 ∨ (∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ x=oddsFactor m) ∨
      ∃ a b : ℕ, 4∣a ∧ Odd b ∧ x=(a:ℝ)/b := by
  induction n generalizing x with
  | zero => exact Or.inl hx
  | succ n ih =>
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hx
    rcases factor_cases hu with rfl | ⟨m,odd,m3,rfl⟩
    · simpa only [one_mul] using ih hv
    · rcases ih hv with rfl | ⟨k,kOdd,k3,rfl⟩ | ⟨a,b,a4,bOdd,rfl⟩
      · exact Or.inr (Or.inl ⟨m,odd,m3,by exact mul_one _⟩)
      · refine Or.inr (Or.inr ⟨(m+1)*(k+1),m*k,?_,odd.mul kOdd,?_⟩)
        · have four := Nat.mul_dvd_mul (factor_even odd) (factor_even kOdd)
          simpa using four
        · dsimp only
          rw [factor_fraction (by omega : 0 < m),factor_fraction (by omega : 0<k),div_mul_div_comm]
          push_cast
          rfl
      · refine Or.inr (Or.inr ⟨(m+1)*a,m*b,?_,odd.mul bOdd,?_⟩)
        · exact a4.trans (dvd_mul_left a (m+1))
        · dsimp only
          rw [factor_fraction (by omega : 0 < m),div_mul_div_comm]
          push_cast
          rfl

private theorem two_not_in_products (n : ℕ) : (2:ℝ)∉products n := by
  intro h
  rcases product_shape h with absurdOne | ⟨m,_,large,eq⟩ | ⟨a,b,a4,bOdd,eq⟩
  · norm_num at absurdOne
  · have mBig : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have lt := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) mBig
    dsimp [oddsFactor] at eq
    simp only [one_div,inv_one] at lt eq
    linarith only [lt,eq]
  · have bPos : (0:ℝ)<b := by exact_mod_cast bOdd.pos
    have ar : (a:ℝ)=2*b := ((eq_div_iff bPos.ne').mp eq).symm
    have an : a=2*b := by exact_mod_cast ar
    obtain ⟨c,hc⟩ := bOdd
    obtain ⟨d,hd⟩ := a4
    omega

/-- A fixed number of odd factors stays away from the limiting abundance two. -/
private theorem bounded_height (n : ℕ) :
    ∃ A : ℕ, ∀ a≥A, (2:ℝ)/(1+1/(2:ℝ)^a) ∉ products n := by
  have inv : Tendsto (fun a : ℕ => 1/(2:ℝ)^a) atTop (𝓝 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have lim : Tendsto (fun a : ℕ => (2:ℝ)/(1+1/(2:ℝ)^a)) atTop (𝓝 2) := by
    have denom : Tendsto (fun a : ℕ => 1+1/(2:ℝ)^a) atTop (𝓝 (1:ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add inv
    change Tendsto ((fun _ : ℕ => (2:ℝ)) / (fun a : ℕ => 1+1/(2:ℝ)^a)) atTop (𝓝 2)
    simpa only [div_one] using
      (Tendsto.div (f:=fun _ : ℕ => (2:ℝ)) tendsto_const_nhds denom one_ne_zero)
  have nh : (products n)ᶜ ∈ 𝓝 (2:ℝ) :=
    (compact_products n).isClosed.isOpen_compl.mem_nhds (two_not_in_products n)
  exact eventually_atTop.mp (lim.eventually nh)

private def completionCore (c a : ℕ) : ℕ :=
  ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)

private theorem normalized_member {c a K : ℕ} {S : Finset ℕ} (oddC : Odd c) (aPos : 0<a)
    (card : c.primeFactors.card+S.card≤K) (Sprime : ∀ p∈S, p.Prime ∧ 3≤p)
    (balance : completionCore c a * (∏ p∈S, (1+p)) = (2*(2^a*c)) * (∏ p∈S,p)) :
    (2:ℝ)/(1+1/(2:ℝ)^a) ∈ products K := by
  let b := 2^a*c
  let f := fun p : ℕ => oddsFactor (p^b.factorization p)
  let C := b.primeFactors.erase 2
  have bPos : 0<b := Nat.mul_pos (Nat.two_pow_pos _) oddC.pos
  have twoD : 2∣b := (dvd_pow_self 2 aPos.ne').trans (dvd_mul_right (2^a) c)
  have twoB : 2∈b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,bPos.ne'⟩
  have twoC : ¬2∣c := by obtain ⟨k,eq⟩ := oddC; omega
  have twoExp : b.factorization 2=a := by
    dsimp [b]
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' oddC.pos.ne',
      Nat.prime_two.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd twoC]
  have coreSub : C ⊆ c.primeFactors := by
    intro p hp
    obtain ⟨p2,pB⟩ := mem_erase.mp hp
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp pB
    rcases prime.dvd_mul.mp div with left | right
    · exact (p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow left))).elim
    · exact Nat.mem_primeFactors.mpr ⟨prime,right,oddC.pos.ne'⟩
  have coreF : ∀ p∈C, f p∈oddFactors := by
    intro p hp
    obtain ⟨p2,pB⟩ := mem_erase.mp hp
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp pB
    have podd := prime.odd_of_ne_two p2
    have large : 3≤p := by have := prime.two_le; omega
    have expPos := prime.factorization_pos_of_dvd bPos.ne' div
    have big : 3≤p^b.factorization p := by
      have low := Nat.pow_le_pow_right prime.pos expPos
      rw [pow_one] at low
      exact large.trans low
    exact factor_mem _ (podd.pow) big
  have simpleF : ∀ p∈S, oddsFactor p∈oddFactors := by
    intro p hp
    obtain ⟨prime,large⟩ := Sprime p hp
    exact factor_mem _ (prime.odd_of_ne_two (by omega)) large
  have bProd : ∏ p∈b.primeFactors, p^b.factorization p = b :=
    Nat.prod_factorization_pow_eq_self bPos.ne'
  have baseRatio : ∏ p∈b.primeFactors, f p = (completionCore c a:ℝ)/b := by
    calc
      _ = ∏ p∈b.primeFactors, (((1+p^b.factorization p):ℕ):ℝ) / ((p^b.factorization p:ℕ):ℝ) := by
        apply prod_congr rfl
        intro p hp
        have prime := (Nat.mem_primeFactors.mp hp).1
        exact (factor_fraction (pow_pos prime.pos _)).trans (by rw [Nat.add_comm])
      _ = _ := by
        rw [prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,bProd]
        rfl
  have simpleRatio : ∏ p∈S, oddsFactor p =
      ((∏ p∈S, (1+p):ℕ):ℝ)/((∏ p∈S,p:ℕ):ℝ) := by
    calc
      _ = ∏ p∈S, (((1+p):ℕ):ℝ)/(p:ℝ) := by
        apply prod_congr rfl
        intro p hp
        exact (factor_fraction (Sprime p hp).1.pos).trans (by rw [Nat.add_comm])
      _ = _ := by rw [prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod]
  have den : (∏ p∈S,p:ℕ)≠0 :=
    ne_of_gt (prod_pos (fun p hp => (Sprime p hp).1.pos))
  have denReal : ((∏ p∈S,p:ℕ):ℝ)≠0 := by exact_mod_cast den
  have bReal : (b:ℝ)≠0 := by exact_mod_cast bPos.ne'
  have normalized : (∏ p∈b.primeFactors, f p)*(∏ p∈S, oddsFactor p)=2 := by
    rw [baseRatio,simpleRatio,div_mul_div_comm]
    apply (div_eq_iff (mul_ne_zero bReal denReal)).mpr
    have eqR : ((completionCore c a * (∏ p∈S, (1+p)) : ℕ):ℝ) =
        (((2*b)*(∏ p∈S,p):ℕ):ℝ) := congrArg (fun z : ℕ => (z:ℝ)) balance
    simp only [Nat.cast_mul,Nat.cast_ofNat] at eqR
    linear_combination eqR
  have fTwo : f 2=1+1/(2:ℝ)^a := by
    simp [f,oddsFactor,twoExp]
  rw [←mul_prod_erase _ _ twoB, fTwo] at normalized
  have membership := product_product (finset_product_mem C f coreF) (finset_product_mem S _ simpleF)
  have enlarged : C.card+S.card≤K :=
    (Nat.add_le_add_right (card_le_card coreSub) S.card).trans card
  have mem := products_mono enlarged membership
  have ratio : (∏ p∈C, f p)*(∏ p∈S, oddsFactor p) = (2:ℝ)/(1+1/(2:ℝ)^a) := by
    apply (eq_div_iff (by positivity : (1+1/(2:ℝ)^a)≠0)).mpr
    change (1+1/(2:ℝ)^a)*(∏ p∈C,f p)*(∏ p∈S,oddsFactor p)=2 at normalized
    linear_combination normalized
  exact ratio ▸ mem

/-- A bound on the total number of odd factors suffices to bound the binary exponent. -/
def H1 : Prop := ∀ K : ℕ, ∃ A : ℕ, ∀ c a : ℕ, ∀ S : Finset ℕ,
  Odd c → 0<a → c.primeFactors.card+S.card≤K → (∀ p∈S, p.Prime ∧ 3≤p) →
  completionCore c a * (∏ p∈S, (1+p)) = (2*(2^a*c)) * (∏ p∈S,p) → a≤A

theorem verified_bounded_support : H1 := by
  intro K
  obtain ⟨A,cut⟩ := bounded_height K
  refine ⟨A,?_⟩
  intro c a S oddC aPos small prime balance
  by_contra! high
  exact cut a high.le (normalized_member oddC aPos small prime balance)

/-- The fork bound only needs to handle a support above a core-dependent size. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, f ∈ S → h ∈ S → q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        6 * h ≤ 1 + f → q ≤ h → f ≤ t →
        ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1.H3 := by
  intro bounded tail c oddC powerful
  obtain ⟨K,B,high⟩ := tail c oddC powerful
  obtain ⟨A,low⟩ := bounded (c.primeFactors.card+K)
  let U := (range (A+1)).sup (fun a => completionCore c a+1)
  refine ⟨max U B,?_⟩
  intro a S
  dsimp only
  intro aFive four sub good balance t tS tSeed f h q fS hS qS pre largest sibling post
    six qh ft p r pp rp pS rS shift
  by_cases small : S.card≤K
  · have aBound := low c a S oddC (by omega) (Nat.add_le_add_left small _)
      (fun z zS => ⟨(good z zS).1,(mem_Icc.mp (sub zS)).1⟩) balance
    have inside : q≤completionCore c a := (mem_Icc.mp (sub qS)).2
    have pair : p*r ∣ 1+q := (dvd_mul_left (p*r) 2).trans shift
    have cube : p*r≤1+q := Nat.le_of_dvd (by omega) pair
    have p_le : p≤p*r := by simpa using (Nat.mul_le_mul_left p rp.one_le)
    have upto : completionCore c a+1 ≤ U :=
      Finset.le_sup (f:=fun j => completionCore c j+1) (mem_range.mpr (by omega))
    have q_le : 1+q ≤ completionCore c a+1 := by omega
    exact (min_le_left p r).trans
      (p_le.trans (cube.trans (q_le.trans (upto.trans (le_max_left U B)))))
  · exact (high a S aFive four (by omega) sub good balance t tS tSeed
      f h q fS hS qS pre largest sibling post six qh ft p r pp rp pS rS shift).trans
        (le_max_right U B)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R1
