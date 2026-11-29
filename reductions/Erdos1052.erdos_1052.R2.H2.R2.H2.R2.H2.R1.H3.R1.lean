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

private def denominatorBound (M : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | n+1, d => denominatorBound M n (M*d^2)

private theorem denominatorBound_formula (M n d : ℕ) :
    denominatorBound M n d = M^(2^n-1)*d^(2^n) := by
  induction n generalizing d with
  | zero => simp [denominatorBound]
  | succ n ih =>
    rw [denominatorBound,ih,mul_pow,←pow_mul]
    have pos : 0 < (2:ℕ)^n := Nat.two_pow_pos _
    have e : (2^n-1)+2^n = 2^(n+1)-1 := by rw [pow_succ]; omega
    have f : 2*2^n=2^(n+1) := by rw [pow_succ']
    rw [←mul_assoc,←pow_add,e,f]

private theorem bound_mono (M n : ℕ) : Monotone (denominatorBound M n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro x y le
    exact ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private theorem bound_grows {M d : ℕ} (one : 1≤M) (pos : 0 < d) : d≤M*d^2 := by
  calc
    _ ≤ d*d := by simpa using (Nat.mul_le_mul_left d (show 1≤d from pos))
    _ ≤ M*d^2 := by rw [pow_two]; simpa using (Nat.mul_le_mul_right (d*d) one)

private theorem bound_covers {M d : ℕ} (one : 1≤M) (pos : 0 < d) (n : ℕ) :
    d≤denominatorBound M n d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (bound_mono M n (bound_grows one pos))

private theorem bound_monotone_count {M d : ℕ} (one : 1≤M) (pos : 0 < d) :
    Monotone (fun n => denominatorBound M n d) := by
  apply monotone_nat_of_le_succ
  intro n
  exact bound_mono M n (bound_grows one pos)

private theorem power_bound {T : ℝ} (pos : 0<T) (n : ℕ) (small : 2*(n:ℝ)≤T) :
    (1+1/T)^n ≤ 1+2*(n:ℝ)/T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lower : 2*(n:ℝ)≤T := by push_cast at small; linarith
    rw [pow_succ]
    calc
      _ ≤ (1+2*(n:ℝ)/T)*(1+1/T) :=
        mul_le_mul_of_nonneg_right (ih lower) (by positivity)
      _ ≤ 1+2*((n+1:ℕ):ℝ)/T := by
        push_cast
        field_simp
        nlinarith only [lower]

private noncomputable def oddsProduct (S : Multiset ℕ) : ℝ := (S.map oddsFactor).prod

private theorem product_representation {n : ℕ} {x : ℝ} (hx : x∈products n) :
    ∃ S : Multiset ℕ, S.card≤n ∧ (∀ m∈S, 0 < m) ∧ x=oddsProduct S := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp,by simp,hx.trans (by simp [oddsProduct])⟩
  | succ n ih =>
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hx
    obtain ⟨S,scard,pos,rfl⟩ := ih hv
    rcases factor_cases hu with rfl | ⟨m,_,large,rfl⟩
    · exact ⟨S,scard.trans (Nat.le_succ _),pos,by simp⟩
    · refine ⟨m::ₘS,by simpa using Nat.succ_le_succ scard,?_,by simp [oddsProduct]⟩
      intro k hk
      rcases Multiset.mem_cons.mp hk with rfl | hit
      · omega
      · exact pos k hit

private theorem prefix_product_lt {S : Multiset ℕ} {u v : ℕ}
    (small : (u:ℝ)/v*oddsProduct S<2) : (u:ℝ)/v<2 := by
  have tail : 1≤oddsProduct S := Multiset.one_le_prod_map (fun m _ => by
    dsimp [oddsFactor]
    linarith [show 0≤(1:ℝ)/m by positivity])
  exact (le_mul_of_one_le_right (by positivity) tail).trans_lt small

private theorem product_gap (K : ℕ) : ∀ n≤K, ∀ (S : Multiset ℕ) (u d : ℕ),
    S.card=n → 0 < d → (∀ m∈S, 0 < m) →
    (u:ℝ)/d*oddsProduct S<2 →
    1/(2*(denominatorBound (8*(K+1)) n d : ℝ)) ≤ 2-(u:ℝ)/d*oddsProduct S := by
  let M := 8*(K+1)
  have Mone : 1≤M := by dsimp [M]; omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nK S u d length dPos positive small
    change 1/(2*(denominatorBound M n d:ℝ)) ≤ 2-(u:ℝ)/d*oddsProduct S
    by_cases near : ∃ m∈S, m≤M*d
    · obtain ⟨m,hm,limit⟩ := near
      have mPos := positive m hm
      obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hm
      have sz : n=T.card+1 := by simpa using length.symm
      have adjust : (u:ℝ)/d*oddsProduct (m::ₘT) =
          ((u*(m+1):ℕ):ℝ)/(↑(d*m):ℝ)*oddsProduct T := by
        simp only [oddsProduct,Multiset.map_cons,Multiset.prod_cons,factor_fraction mPos,
          Nat.cast_mul]
        rw [← div_mul_div_comm]
        ring
      rw [adjust] at small ⊢
      have dNext : 0 < d*m := Nat.mul_pos dPos mPos
      have rest := ih T.card (by omega) (by omega) T (u*(m+1)) (d*m) rfl dNext
        (fun a ha => positive a (Multiset.mem_cons_of_mem ha)) small
      have cap : denominatorBound M T.card (d*m) ≤ denominatorBound M n d := by
        rw [sz,denominatorBound]
        apply bound_mono
        exact (Nat.mul_le_mul_left d limit).trans_eq (by ring)
      have capPos : (0:ℝ)<denominatorBound M T.card (d*m) := by
        exact_mod_cast (dNext.trans_le (bound_covers Mone dNext _))
      have capRe : (denominatorBound M T.card (d*m):ℝ) ≤ denominatorBound M n d := by exact_mod_cast cap
      exact (one_div_le_one_div_of_le (by positivity) (by linarith : 2*(denominatorBound M T.card (d*m):ℝ) ≤
        2*(denominatorBound M n d:ℝ))).trans rest
    · push Not at near
      let V : ℝ := ↑(M*d)
      have Vpos : 0<V := by dsimp [V]; positivity
      have dR : (0:ℝ)<d := by exact_mod_cast dPos
      have enough : 2*(n:ℝ)≤V := by
        dsimp [V]
        have h : (8*(K+1))*1≤8*(K+1)*d := Nat.mul_le_mul_left _ dPos
        exact_mod_cast (show 2*n≤8*(K+1)*d by omega)
      have tail : oddsProduct S≤(1+1/V)^n := by
        rw [← length]
        unfold oddsProduct
        calc
          _ ≤ (S.map (fun _ : ℕ => 1+1/V)).prod := by
            apply Multiset.prod_map_le_prod_map₀
            · intro m _
              dsimp [oddsFactor]
              positivity
            · intro m hm
              have mLarge : V≤(m:ℝ) := by
                dsimp [V]
                exact_mod_cast (near m hm).le
              exact add_le_add_right (one_div_le_one_div_of_le Vpos mLarge) _
          _ = _ := by simp
      have bound : oddsProduct S≤1+1/(4*(d:ℝ)) := calc
        _ ≤ 1+2*(n:ℝ)/V := tail.trans (power_bound Vpos n enough)
        _ ≤ _ := by
          apply add_le_add_right
          apply (div_le_div_iff₀ Vpos (by positivity)).mpr
          have nR : (n:ℝ)≤K := by exact_mod_cast nK
          have eqV : V=8*((K:ℝ)+1)*(d:ℝ) := by dsimp [V,M]; push_cast; ring
          rw [eqV]
          nlinarith only [mul_le_mul_of_nonneg_right nR dR.le]
      have pre := prefix_product_lt small
      have natPre : u<2*d := by exact_mod_cast (div_lt_iff₀ dR).mp pre
      have prefixCap : (u:ℝ)/d≤2-1/(d:ℝ) := by
        have realPre : (u:ℝ)+1≤2*d := by exact_mod_cast (Nat.succ_le_of_lt natPre)
        apply (div_le_iff₀ dR).mpr
        field_simp
        linarith
      have replaced := mul_le_mul_of_nonneg_left bound (show 0≤(u:ℝ)/d by positivity)
      have extra := mul_le_mul_of_nonneg_right pre.le (show 0≤1/(4*(d:ℝ)) by positivity)
      have raw : 1/(2*(d:ℝ)) ≤ 2-(u:ℝ)/d*oddsProduct S := by
        have twice : (2:ℝ)*(1/(4*(d:ℝ)))=1/(2*(d:ℝ)) := by ring
        rw [twice] at extra
        have twice' : 2*(1/(2*(d:ℝ)))=1/(d:ℝ) := by ring
        rw [←twice'] at prefixCap
        nlinarith only [prefixCap,replaced,extra]
      have cap : (d:ℝ)≤denominatorBound M n d := by exact_mod_cast bound_covers Mone dPos n
      exact (one_div_le_one_div_of_le (by positivity) (by linarith : 2*(d:ℝ)≤
        2*(denominatorBound M n d:ℝ))).trans raw

private theorem effective_height {K a : ℕ} (member : (2:ℝ)/(1+1/(2:ℝ)^a) ∈ products K) :
    a ≤ Nat.log 2 (4*denominatorBound (8*(K+1)) K 1) := by
  obtain ⟨S,size,pos,eq⟩ := product_representation member
  have atMost : (2:ℝ)/(1+1/(2:ℝ)^a)<2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have plus : 0 < (1:ℝ)/(2:ℝ)^a := by positivity
    nlinarith
  have small : ((1:ℕ):ℝ)/((1:ℕ):ℝ)*oddsProduct S<2 := by
    simpa only [Nat.cast_one,div_one,one_mul,←eq] using atMost
  have gap := product_gap K S.card size S 1 1 rfl (by decide) pos small
  simp only [Nat.cast_one,div_one,one_mul,←eq] at gap
  have exactGap : 2-(2:ℝ)/(1+1/(2:ℝ)^a)=2/((2:ℝ)^a+1) := by
    field_simp
    ring
  rw [exactGap] at gap
  have dsmall : (0:ℝ)<denominatorBound (8*(K+1)) S.card 1 := by
    exact_mod_cast (bound_covers (M:=8*(K+1)) (d:=1) (by omega) (by decide) S.card)
  have dlarge : (denominatorBound (8*(K+1)) S.card 1 : ℝ) ≤ denominatorBound (8*(K+1)) K 1 := by
    exact_mod_cast (bound_monotone_count (M:=8*(K+1)) (d:=1) (by omega) (by decide) size)
  have force : (2:ℝ)^a+1 ≤ 4*denominatorBound (8*(K+1)) K 1 := by
    have hg := (div_le_div_iff₀ (show 0<2*(denominatorBound (8*(K+1)) S.card 1:ℝ) by positivity)
      (by positivity : 0<(2:ℝ)^a+1)).mp gap
    linarith
  apply Nat.le_log_of_pow_le (by decide)
  exact_mod_cast ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans force)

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

/-- An explicit recursive bound on the binary exponent. -/
theorem effective_binary_exponent_bound {K c a : ℕ} {S : Finset ℕ}
    (oddC : Odd c) (aPos : 0<a) (card : c.primeFactors.card+S.card≤K)
    (prime : ∀ p∈S, p.Prime ∧ 3≤p)
    (balance : completionCore c a * (∏ p∈S, (1+p)) = (2*(2^a*c)) * (∏ p∈S,p)) :
    a≤Nat.log 2 (4*(8*(K+1))^(2^K-1)) := by
  have bound := effective_height (normalized_member oddC aPos card prime balance)
  simpa only [denominatorBound_formula,one_pow,mul_one] using bound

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
