import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1
import Mathlib

/-! # Countable blocks and repeated pair selections for Erdős 1174(ii) -/
-- Credit: @kumagi

namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1

open Cardinal Set Filter
open scoped Cardinal Filter

/- A pair is called rare if at most continuum many blocks contain it.
The first lemma provides a countable coloring on rare pairs which rules
out even a monochromatic triangle inside any one block. The second task
asks for a family in which selecting a pair from each block in every
round must repeat some pair in unboundedly many rounds.
-/

/-- Code all blocks simultaneously, agreeing on blocks sharing a rare pair. -/
def H1 : Prop :=
  ∀ (V : Type) (A : Set (Set V)), (∀ B ∈ A, B.Countable) →
    ∃ code : A → V → ℕ → Bool,
      (∀ B : A, Set.InjOn (code B) B.val) ∧
      ∀ B D : A, ∀ x ∈ B.val, ∀ y ∈ B.val, x ≠ y → x ∈ D.val → y ∈ D.val →
        #{C : A | x ∈ C.val ∧ y ∈ C.val} ≤ 𝔠 → code B = code D

/-- The unresolved set-system problem. Blocks are distinct countably
infinite sets. Every uncountable set contains a rare pair. -/
def H2 : Prop :=
  ∃ (V : Type) (A : Set (Set V)),
    (∀ B ∈ A, B.Countable ∧ B.Infinite) ∧
    (∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      𝔠 < #{B : A | x ∈ B.val ∧ y ∈ B.val}) → S.Countable) ∧
    ∀ pick : ℕ → A → V × V,
      (∀ n B, (pick n B).1 ∈ B.val ∧ (pick n B).2 ∈ B.val ∧ (pick n B).1 ≠ (pick n B).2) →
      ∃ p : V × V, ∀ n : ℕ, ∃ m ≥ n, ∃ B : A, pick m B = p

lemma union_small {X Y : Type} (S : Set X) (T : X → Set Y) (hS : #S ≤ 𝔠)
    (hT : ∀ x ∈ S, #(T x) ≤ 𝔠) : #(⋃ x ∈ S, T x) ≤ 𝔠 := by
  apply le_trans (mk_biUnion_le T S)
  exact Cardinal.mul_le_of_le aleph0_le_continuum hS
    (ciSup_le' fun x => hT x.val x.property)

/-- A finite path from a given point stays in a set of size at most continuum. -/
lemma reachable_small {X : Type} (R : X → X → Prop)
    (h : ∀ x, #{y | R x y} ≤ 𝔠) (x : X) :
    #{y | Relation.ReflTransGen R x y} ≤ 𝔠 := by
  let step (S : Set X) := ⋃ z ∈ S, {y | R z y}
  let L (n : ℕ) := step^[n] {x}
  have hs (n : ℕ) : L (n+1) = step (L n) := Function.iterate_succ_apply' _ _ _
  have hL : ∀ n, #(L n) ≤ 𝔠 := by
    intro n
    induction n with
    | zero =>
      change #({x} : Set X) ≤ 𝔠
      rw [mk_singleton]
      exact one_le_aleph0.trans aleph0_le_continuum
    | succ n ih =>
      rw [hs]
      exact union_small (L n) (fun z => {y | R z y}) ih (fun z _ => h z)
  have hsub : {y | Relation.ReflTransGen R x y} ⊆ ⋃ n, L n := by
    intro y hy
    change Relation.ReflTransGen R x y at hy
    apply Set.mem_iUnion.mpr
    induction hy with
    | refl => exact ⟨0,Set.mem_singleton x⟩
    | @tail a b _ hab ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [hs]
      exact mem_iUnion₂.mpr ⟨a,hn,hab⟩
  apply le_trans (mk_le_mk_of_subset hsub)
  apply le_trans (mk_iUnion_le L)
  exact Cardinal.mul_le_of_le aleph0_le_continuum
    (mk_nat.le.trans aleph0_le_continuum) (ciSup_le hL)

lemma codes : H1 := by
  classical
  intro V A hc
  let I (p : V × V) := {B : A | p.1 ∈ B.val ∧ p.2 ∈ B.val}
  let R (B D : A) := ∃ p : V × V, B ∈ I p ∧ D ∈ I p ∧ #(I p) ≤ 𝔠
  have hr : ∀ B, #{D | R B D} ≤ 𝔠 := by
    intro B
    let P := {p : V × V | B ∈ I p ∧ #(I p) ≤ 𝔠}
    have hP : P.Countable := ((hc B.val B.property).prod (hc B.val B.property)).mono
      (fun _ hp => hp.1)
    have hsub : {D | R B D} ⊆ ⋃ p ∈ P, I p := by
      rintro D ⟨p,hb,hd,hs⟩
      exact mem_iUnion₂.mpr ⟨p,⟨hb,hs⟩,hd⟩
    exact (mk_le_mk_of_subset hsub).trans (union_small P I
      ((mk_le_aleph0_iff.mpr hP.to_subtype).trans aleph0_le_continuum) (fun _ hp => hp.2))
  let U (B : A) := ⋃ D ∈ {D | Relation.ReflTransGen R B D}, (D : A).val
  have hU (B : A) : #(U B) ≤ 𝔠 :=
    union_small _ (fun D : A => D.val) (reachable_small R hr B) (fun D _ =>
      (mk_le_aleph0_iff.mpr (hc D.val D.property).to_subtype).trans aleph0_le_continuum)
  have he (B D : A) (h : R B D) : U D ⊆ U B := by
    intro x hx
    obtain ⟨W,hW,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨W,Relation.ReflTransGen.head h hW,hx⟩
  have hex (T : Set V) : ∃ f : V → ℕ → Bool, Set.InjOn f T ∨ 𝔠 < #T := by
    by_cases ht : #T ≤ 𝔠
    · have ht' : #T ≤ #(ℕ → Bool) := by
        simpa only [mk_arrow,Cardinal.lift_id,mk_bool,mk_nat,two_power_aleph0] using ht
      obtain ⟨g⟩ := (Cardinal.le_def _ _).mp ht'
      refine ⟨fun x => if h : x ∈ T then g ⟨x,h⟩ else fun _ => false,Or.inl ?_⟩
      intro x hx y hy hxy
      dsimp only at hxy
      rw [dif_pos hx,dif_pos hy] at hxy
      exact Subtype.mk.inj (g.injective hxy)
    exact ⟨fun _ _ => false,Or.inr (lt_of_not_ge ht)⟩
  choose f hf using hex
  refine ⟨fun B => f (U B),?_,?_⟩
  · intro B
    exact ((hf _).resolve_right (not_lt.mpr (hU B))).mono (fun x hx => mem_iUnion₂.mpr ⟨B,Relation.ReflTransGen.refl,hx⟩)
  intro B D x hx y hy _ hx' hy' hs
  exact congrArg f (Set.Subset.antisymm
    (he D B ⟨(x,y),⟨hx',hy'⟩,⟨hx,hy⟩,hs⟩)
    (he B D ⟨(x,y),⟨hx,hy⟩,⟨hx',hy'⟩,hs⟩))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ebe82fb626669af723c415457da375741c46507/proofs/Erdos1199.erdos_1199.R1.H2.R1.H2.lean#L744-L793 (via LTS Wiki)
theorem ramsey_pairs {κ : Type*} [Finite κ] (χ : ℕ → ℕ → κ) (S : Set ℕ) (hS : S.Infinite) :
    ∃ (k : κ) (u : ℕ → ℕ), StrictMono u ∧ (∀ i, u i ∈ S) ∧
      ∀ i j, i < j → χ (u i) (u j) = k := by
  have := hS.cofinite_inf_principal_neBot
  let U : Ultrafilter ℕ := Ultrafilter.of (cofinite ⊓ 𝓟 S)
  have hUle : (U : Filter ℕ) ≤ cofinite ⊓ 𝓟 S := Ultrafilter.of_le _
  have hSU : S ∈ U := (le_trans hUle inf_le_right) (mem_principal_self S)
  have hIoi : ∀ n : ℕ, Set.Ioi n ∈ U := fun n =>
    (le_trans hUle inf_le_left) (Nat.cofinite_eq_atTop ▸ Ioi_mem_atTop n)
  -- typical colour at each point
  have hc : ∀ i, ∃ a : κ, U.map (χ i) = pure a := fun i => Ultrafilter.eq_pure_of_finite _
  choose c hc using hc
  have hcU : ∀ i, {j | χ i j = c i} ∈ U := by
    intro i
    have : ({c i} : Set κ) ∈ U.map (χ i) := by rw [hc i]; exact Ultrafilter.mem_pure.2 rfl
    exact this
  obtain ⟨k, hk⟩ := Ultrafilter.eq_pure_of_finite (U.map c)
  have hA : {i | c i = k} ∈ U := by
    have : ({k} : Set κ) ∈ U.map c := by rw [hk]; exact Ultrafilter.mem_pure.2 rfl
    exact this
  let A : Set ℕ := S ∩ {i | c i = k}
  have hAU : A ∈ U := Filter.inter_mem hSU hA
  -- recursion on U-large subsets of A
  let T := {B : Set ℕ // B ∈ U ∧ B ⊆ A}
  have hne : ∀ B : T, B.1.Nonempty := fun B => Ultrafilter.nonempty_of_mem B.2.1
  let pick : T → ℕ := fun B => (hne B).some
  have hpick : ∀ B : T, pick B ∈ B.1 := fun B => (hne B).some_mem
  let step : T → T := fun B =>
    ⟨B.1 ∩ {j | χ (pick B) j = k} ∩ Set.Ioi (pick B), by
      refine ⟨Filter.inter_mem (Filter.inter_mem B.2.1 ?_) (hIoi _), fun x hx => B.2.2 hx.1.1⟩
      have hp : c (pick B) = k := (B.2.2 (hpick B)).2
      simpa [hp] using hcU (pick B)⟩
  let Bs : ℕ → T := fun n => step^[n] ⟨A, hAU, le_rfl⟩
  have hBs : ∀ n, Bs (n + 1) = step (Bs n) := fun n => by
    simp only [Bs]; rw [Function.iterate_succ_apply']
  let u : ℕ → ℕ := fun n => pick (Bs n)
  have hsub : ∀ m n, m ≤ n → (Bs n).1 ⊆ (Bs m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih =>
      rw [hBs]
      exact fun x hx => ih hx.1.1
  have key : ∀ i j, i < j → χ (u i) (u j) = k ∧ u i < u j := by
    intro i j hij
    have h1 : u j ∈ (Bs (i + 1)).1 := hsub _ _ hij (hpick _)
    rw [hBs] at h1
    exact ⟨h1.1.2, h1.2⟩
  refine ⟨k, u, fun i j hij => (key i j hij).2, fun i => ((Bs i).2.2 (hpick _)).1,
    fun i j hij => (key i j hij).1⟩
lemma bounded_block {V : Type} (A : Set (Set V))
    (hr : ∀ pick : ℕ → A → V × V,
      (∀ n B, (pick n B).1 ∈ B.val ∧ (pick n B).2 ∈ B.val ∧ (pick n B).1 ≠ (pick n B).2) →
      ∃ p : V × V, ∀ n : ℕ, ∃ m ≥ n, ∃ B : A, pick m B = p)
    (w : V × V → ℕ) :
    ∃ B : A, ∃ n : ℕ, ∀ x ∈ B.val, ∀ y ∈ B.val, x ≠ y → w (x,y) < n := by
  classical
  by_contra! h
  have hsel (n : ℕ) (B : A) :
      ∃ p : V × V, (p.1 ∈ B.val ∧ p.2 ∈ B.val ∧ p.1 ≠ p.2) ∧ n ≤ w p := by
    obtain ⟨x,hx,y,hy,hne,hw⟩ := h B n
    exact ⟨(x,y),⟨hx,hy,hne⟩,hw⟩
  choose pick hp using hsel
  obtain ⟨p,hp'⟩ := hr pick (fun n B => (hp n B).1)
  obtain ⟨m,hm,B,he⟩ := hp' (w p + 1)
  have hw := (hp m B).2
  rw [he] at hw
  omega

lemma thin {V : Type} (B : Set V) (hi : B.Infinite)
    (w : V × V → ℕ) (n : ℕ) (hw : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → w (x,y) < n) :
    ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, f i ∈ B) ∧
      ∀ i j, i < j → w (f i,f j) = w (f 0,f 1) := by
  let g : ℕ → V := fun i => (hi.natEmbedding B i).val
  have hg : Function.Injective g := Subtype.val_injective.comp (hi.natEmbedding B).injective
  have hB (i : ℕ) : g i ∈ B := (hi.natEmbedding B i).property
  let χ (i j : ℕ) : Fin (n+1) := ⟨min (w (g i,g j)) n,by omega⟩
  obtain ⟨k,u,hu,_,hχ⟩ := ramsey_pairs χ Set.univ Set.infinite_univ
  have hval (i j : ℕ) (h : i < j) : w (g (u i),g (u j)) = k.val := by
    have ht := congrArg Fin.val (hχ i j h)
    have hn := hw _ (hB (u i)) _ (hB (u j)) (hg.ne (hu h).ne)
    simpa only [χ,min_eq_left hn.le] using ht
  exact ⟨g ∘ u,hg.comp hu.injective,fun i => hB _,fun i j h =>
    (hval i j h).trans (hval 0 1 (by decide)).symm⟩

/- Use the differing-bit idea from @pRizz, desk note 1248644, separately
on the block components. The coordinate chosen for a rare pair is valid
in every block containing the pair. Zero is reserved for frequent pairs. -/
lemma mark_pairs {V : Type} (A : Set (Set V)) (hc : ∀ B ∈ A, B.Countable) (h1 : H1) :
    ∃ d : V × V → ℕ, ∀ B : A, ∀ x ∈ B.val, ∀ y ∈ B.val, ∀ z ∈ B.val,
      x ≠ y → y ≠ z → x ≠ z →
      d (x,y) = d (x,z) → d (x,y) = d (y,z) →
      𝔠 < #{D : A | x ∈ D.val ∧ y ∈ D.val} := by
  classical
  obtain ⟨f,hinj,hsame⟩ := h1 V A hc
  let I (p : V × V) := {B : A | p.1 ∈ B.val ∧ p.2 ∈ B.val}
  have hex (p : V × V) : ∃ k : ℕ, ∀ B ∈ I p, p.1 ≠ p.2 →
      (k = 0 → 𝔠 < #(I p)) ∧ (∀ j, k = j+1 → f B p.1 j ≠ f B p.2 j) := by
    by_cases h : (I p).Nonempty ∧ p.1 ≠ p.2 ∧ #(I p) ≤ 𝔠
    · obtain ⟨⟨D,hD⟩,hne,hsize⟩ := h
      have hne' : f D p.1 ≠ f D p.2 := fun e => hne (hinj D hD.1 hD.2 e)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne'
      refine ⟨j+1,fun B hB _ => ⟨by omega,?_⟩⟩
      intro i hi
      have he := hsame B D p.1 hB.1 p.2 hB.2 hne hD.1 hD.2 hsize
      rw [he,show i = j by omega]
      exact hj
    · refine ⟨0,fun B hB hne => ⟨?_,by intro j hj; omega⟩⟩
      exact fun _ => lt_of_not_ge fun hle => h ⟨⟨B,hB⟩,hne,hle⟩
  choose d hd using hex
  refine ⟨d,?_⟩
  intro B x hx y hy z hz hxy hyz hxz ha hb
  have h := hd (x,y) B ⟨hx,hy⟩ hxy
  cases he : d (x,y) with
  | zero => exact h.1 he
  | succ j =>
    have h₁ : f B x j ≠ f B y j := h.2 j he
    have h₂ : f B x j ≠ f B z j := (hd (x,z) B ⟨hx,hz⟩ hxz).2 j (ha.symm.trans he)
    have h₃ : f B y j ≠ f B z j := (hd (y,z) B ⟨hy,hz⟩ hyz).2 j (hb.symm.trans he)
    have hp : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
    exact (hp _ _ _ h₁ h₂ h₃).elim

/-- Keep only pairs that occur together in more than continuum many blocks. -/
lemma frequent {V : Type} (A : Set (Set V)) (h1 : H1)
    (hA : ∀ B ∈ A, B.Countable ∧ B.Infinite)
    (hr : ∀ pick : ℕ → A → V × V,
      (∀ n B, (pick n B).1 ∈ B.val ∧ (pick n B).2 ∈ B.val ∧ (pick n B).1 ≠ (pick n B).2) →
      ∃ p : V × V, ∀ n : ℕ, ∃ m ≥ n, ∃ B : A, pick m B = p) :
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → (f i ≠ f j ∧ 𝔠 < #{B : A | f i ∈ B.val ∧ f j ∈ B.val})) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k := by
  classical
  let E (x y : V) := x ≠ y ∧ 𝔠 < #{B : A | x ∈ B.val ∧ y ∈ B.val}
  have hsym : ∀ x y, E x y → E y x := by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rw [show {B : A | y ∈ B.val ∧ x ∈ B.val} =
      {B : A | x ∈ B.val ∧ y ∈ B.val} by ext; exact and_comm]
    exact h.2
  intro c hc
  obtain ⟨d,hd⟩ := mark_pairs A (fun B hB => (hA B hB).1) h1
  let w (p : V × V) := Nat.pair (c p.1 p.2) (d p)
  obtain ⟨B,n,hb⟩ := bounded_block A hr w
  obtain ⟨f,hf,hmem,hmono⟩ := thin B.val (hA B.val B.property).2 w n hb
  have hconst (i j : ℕ) (h : i < j) :
      c (f i) (f j) = c (f 0) (f 1) ∧ d (f i,f j) = d (f 0,f 1) :=
    Nat.pair_eq_pair.mp (hmono i j h)
  have hadj (i j : ℕ) (h : i < j) : E (f i) (f j) := by
    have ht := hconst i j h
    have hu := hconst i (j+1) (by omega)
    have hv := hconst j (j+1) (by omega)
    exact ⟨hf.ne h.ne,hd B _ (hmem i) _ (hmem j) _ (hmem (j+1))
      (hf.ne h.ne) (hf.ne (by omega)) (hf.ne (by omega))
      (ht.2.trans hu.2.symm) (ht.2.trans hv.2.symm)⟩
  refine ⟨f,hf,?_,c (f 0) (f 1),?_⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact hadj i j h
    · exact hsym _ _ (hadj j i h)
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact (hconst i j h).1
    · exact (hc _ _).trans (hconst j i h).1

lemma selections {V : Type} (E : V → V → Prop) (hr : ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → E (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k) :
    let A := {B : Set V | B.Infinite ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → E x y}
    ∀ pick : ℕ → A → V × V,
      (∀ n B, (pick n B).1 ∈ B.val ∧ (pick n B).2 ∈ B.val ∧ (pick n B).1 ≠ (pick n B).2) →
      ∃ p : V × V, ∀ n : ℕ, ∃ m ≥ n, ∃ B : A, pick m B = p := by
  classical
  intro A pick hp
  by_contra! h
  choose N hN using h
  let c (x y : V) := max (N (x,y)) (N (y,x))
  obtain ⟨f,hf,hadj,k,hmono⟩ := hr c (fun _ _ => max_comm _ _)
  have hB : Set.range f ∈ A := by
    refine ⟨Set.infinite_range_of_injective hf,?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact hadj i j (fun he => hne (congrArg f he))
  let B : A := ⟨Set.range f,hB⟩
  obtain ⟨hx,hy,hne⟩ := hp k B
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hij : i ≠ j := fun e => hne (hi.symm.trans ((congrArg f e).trans hj))
  have hk : N (pick k B) ≤ k := by
    have hle : N (f i,f j) ≤ k := (le_max_left _ _).trans (hmono i j hij).le
    rw [hi,hj] at hle
    exact hle
  exact hN (pick k B) k hk B rfl


/-- Any witness continues to force an infinite monochromatic clique after
simultaneously deleting all pairs lying in at most continuum many infinite cliques. -/
theorem prune {V : Type} (E : V → V → Prop)
    (hs : ∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) → S.Countable)
    (hr : ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → E (f i) (f j)) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k) :
    let A := {B : Set V | B.Infinite ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → E x y}
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → (f i ≠ f j ∧ 𝔠 < #{B : A | f i ∈ B.val ∧ f j ∈ B.val})) ∧
        ∃ k : ℕ, ∀ i j, i ≠ j → c (f i) (f j) = k := by
  intro A
  exact frequent A codes (fun B hB => ⟨hs B hB.2,hB.1⟩) (selections E hr)

/-- Conversely, take the countably infinite cliques as blocks. A point-finite
sequence of selections would provide a coloring by cutoff rounds. -/
theorem converse : OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H2 → H2 := by
  classical
  rintro ⟨V,E,_,_,hs,hr⟩
  let A := {B : Set V | B.Infinite ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → E x y}
  refine ⟨V,A,fun B hB => ⟨hs B hB.2,hB.1⟩,?_,selections E hr⟩
  · intro S h
    apply hs
    intro x hx y hy hne
    have ht := h x hx y hy hne
    have hn : ({B : A | x ∈ B.val ∧ y ∈ B.val} : Set A).Nonempty := by
      by_contra hno
      simp [Set.not_nonempty_iff_eq_empty.mp hno] at ht
    obtain ⟨B,hx',hy'⟩ := hn
    exact B.property.2 x hx' y hy' hne

theorem main : H1 → H2 → OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H2 := by
  classical
  rintro h1 ⟨V,A,hA,hs,hr⟩
  let E (x y : V) := x ≠ y ∧ 𝔠 < #{B : A | x ∈ B.val ∧ y ∈ B.val}
  have hsym : ∀ x y, E x y → E y x := by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rw [show {B : A | y ∈ B.val ∧ x ∈ B.val} =
      {B : A | x ∈ B.val ∧ y ∈ B.val} by ext; exact and_comm]
    exact h.2
  refine ⟨V,E,fun x h => h.1 rfl,hsym,fun S h => hs S
    (fun x hx y hy hne => (h x hx y hy hne).2),frequent A h1 hA hr⟩

end OMA.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1
