import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

/-!
# Wilf's inequality via a minimum-depth Apéry vertex

Credit: @kumagi

Use Eliahou's depth on active nonzero Apéry elements (arXiv:1909.03699).
If there are at least six, take x adjacent to a vertex of minimum depth.
Any two distinct vertices outside x have insufficient combined depth for
an edge. This bypasses a classification by maximum matchings.

The weighted sum of unordered pairs also bounds the embedding dimension
of a counterexample by the number of active vertices. Together these
estimates leave at most five vertices. At five vertices, five pairs among
the three smallest depths cannot contribute. The dimension-three argument
from the merged sibling H3 leaves only embedding dimension four and
multiplicities 9 through 12.

The Apéry counting below also draws on the merged sibling H1's use of
disjoint strings and its counting of primitive elements.
https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H1.lean
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H2_R1

open Finset AddSubmonoid WilfNumericalSemigroupConjecture

private lemma three_sum {V : Finset ℕ} {d : ℕ → ℕ} {a x u v : ℕ}
    (hV : 6 ≤ V.card) (ha : ∀ i ∈ V, d a ≤ d i)
    (hx : x ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (hxu : u ≠ x) (hxv : v ≠ x) (huv : u ≠ v) :
    d x + d u + d v + 3*d a ≤ ∑ i ∈ V, d i := by
  let T : Finset ℕ := {x,u,v}
  have sub : T ⊆ V := by
    intro z hz
    simp [T] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have ct : T.card = 3 := by simp [T,Ne.symm hxu,Ne.symm hxv,huv]
  have hs : 3*d a ≤ ∑ i ∈ V \ T, d i := by
    calc
      _ ≤ (V \ T).card * d a := Nat.mul_le_mul_right _ (by rw [card_sdiff_of_subset sub]; omega)
      _ = ∑ _i ∈ V \ T, d a := by simp
      _ ≤ _ := sum_le_sum fun i h => ha i (mem_sdiff.mp h).1
  have he := sum_sdiff (f := d) sub
  have ht : ∑ i ∈ T, d i = d x + (d u + d v) := by
    simp [T,Ne.symm hxu,Ne.symm hxv,huv]
  omega

/-- The minimum-depth test for a star. The additional assertion supplies
the depth budget when a loop occurs away from the centre. -/
private lemma star_depth {V : Finset ℕ} {d : ℕ → ℕ} {q : ℕ}
    (hV : 6 ≤ V.card) (pos : ∀ i ∈ V, 1 ≤ d i)
    (small : ∑ i ∈ V, d i < 2*q)
    (partners : ∀ i ∈ V, ∃ x ∈ V, q ≤ d i + d x + 1) :
    ∃ x ∈ V, (∀ u ∈ V, ∀ v ∈ V, u ≠ x → v ≠ x → u ≠ v → d u + d v + 1 < q) ∧
      (∀ u ∈ V, u ≠ x → q ≤ 2*d u+1 → 3*q ≤ 2*(∑ i ∈ V, d i)) := by
  obtain ⟨a,hav,ha⟩ := exists_min_image V d (card_pos.mp (by omega))
  obtain ⟨x,hx,hedge⟩ := partners a hav
  have hpos := pos a hav
  refine ⟨x,hx,?_,?_⟩
  · intro u hu v hv hxu hxv huv
    have := three_sum hV ha hx hu hv hxu hxv huv
    omega
  · intro u hu hxu hloop
    have hcard : ({x,u} : Finset ℕ).card < V.card := by simp [Ne.symm hxu]; omega
    obtain ⟨v,hv,hout⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert,mem_singleton,not_or] at hout
    have := three_sum hV ha hx hu hv hxu hout.1 (Ne.symm hout.2)
    omega

/-- In a star with a possible extra loop at y, the only active composites
are 2x and x+y. This uses closure of the Apéry set under taking subsums. -/
private lemma star_composites {A V : Finset ℕ} {x y : ℕ}
    (pos : ∀ i ∈ A, 0 < i)
    (active : ∀ i ∈ V, i ∈ A ∧ ∃ j ∈ A, i+j ∈ A)
    (many : 6 ≤ V.card)
    (subs : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i+j+k ∈ A → j+k ∈ A)
    (star : ∀ i ∈ A, ∀ j ∈ A, i+j ∈ A → i=x ∨ j=x ∨ (i=y ∧ j=y)) :
    ∀ i ∈ V, ∀ s ∈ A, ∀ t ∈ A, i=s+t → i=x+x ∨ i=x+y := by
  have two (s t z : ℕ) (hs : s ∈ A) (ht : t ∈ A) (hz : z ∈ A) (h : s+t+z ∈ A) :
      s=x ∨ t+z=x ∨ (s=y ∧ t+z=y) :=
    star _ hs _ (subs s hs t ht z hz h) (by rwa [← add_assoc])
  have prim (s t : ℕ) (hs : s ∈ A) (ht : t ∈ A) : s+t ≠ x := by
    intro he
    have card : ({x,y,s,t} : Finset ℕ).card < V.card := by
      have := card_insert_le x ({y,s,t} : Finset ℕ)
      have := card_insert_le y ({s,t} : Finset ℕ)
      have := card_insert_le s ({t} : Finset ℕ)
      rw [card_singleton] at this
      omega
    obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card card
    simp only [mem_insert,mem_singleton,not_or] at out
    obtain ⟨hz',w,hw,hwz⟩ := active z hz
    have ew := star z hz' w hw hwz
    have ex : w=x := by omega
    have h : s+t+z ∈ A := by rw [he,← ex,add_comm]; exact hwz
    have h' := two s t z hs ht hz' h
    have h'' := two t s z ht hs hz' (by rwa [add_comm t s])
    have := pos s hs
    have := pos t ht
    have := pos z hz'
    omega
  intro i hi s hs t ht he
  obtain ⟨_,z,hz,h⟩ := active i hi
  rw [he] at h
  have h' := two s t z hs ht hz h
  have h'' := two t s z ht hs hz (by rwa [add_comm t s])
  have := prim s z hs hz
  have := prim t z ht hz
  have := pos z hz
  omega


private lemma few_vertices {A V : Finset ℕ} {m e q : ℕ} {d : ℕ → ℕ}
    (hm : m ≤ A.card+1) (he : 2*e < m) (bad : e*(q+∑ i ∈ V, d i) < m*q)
    (small : ∑ i ∈ V, d i < 2*q)
    (pos : ∀ i ∈ A, 0 < i) (dp : ∀ i ∈ V, 1 ≤ d i)
    (active : ∀ i, i ∈ V ↔ i ∈ A ∧ ∃ j ∈ A, i+j ∈ A)
    (subs : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i+j+k ∈ A → j+k ∈ A)
    (edge : ∀ i ∈ A, ∀ j ∈ A, i+j ∈ A → q ≤ d i+d j+1)
    (gen : ∀ U : Finset ℕ, U ⊆ A → ∀ R : Finset ℕ,
      (∀ z ∈ U, ∀ i ∈ A, ∀ j ∈ A, z=i+j → z ∈ R) → U.card+1 ≤ e+R.card) :
    V.card ≤ 5 := by
  by_contra! large
  have left (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (h : i+j ∈ A) : i ∈ V :=
    (active _).mpr ⟨hi,j,hj,h⟩
  have right (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (h : i+j ∈ A) : j ∈ V :=
    left _ _ hj hi (by rwa [add_comm])
  have act := fun i (hi : i ∈ V) => (active i).mp hi
  have vsub : V ⊆ A := fun i hi => (act i hi).1
  obtain ⟨x,hx,hstar,hloop⟩ := star_depth large dp small (by
    intro i hi
    obtain ⟨hi',j,hj,h⟩ := act i hi
    exact ⟨j,right i j hi' hj h,edge i hi' j hj h⟩)
  have on (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (h : i+j ∈ A)
      (u : i ≠ x) (v : j ≠ x) : i=j := by
    by_contra ne
    exact (not_lt_of_ge (edge i hi j hj h))
      (hstar i (left i j hi hj h) j (right i j hi hj h) u v ne)
  obtain ⟨y,hy,hs⟩ : ∃ y, (y=x ∨ 3*q ≤ 2*(∑ i ∈ V, d i)) ∧
      ∀ i ∈ A, ∀ j ∈ A, i+j ∈ A → i=x ∨ j=x ∨ (i=y ∧ j=y) := by
    by_cases h : ∃ y ∈ A, y ≠ x ∧ y+y ∈ A
    · obtain ⟨y,ha,ne,hh⟩ := h
      have hy := left y y ha ha hh
      have hy' := edge y ha y ha hh
      refine ⟨y,Or.inr (hloop y hy ne (by omega)),?_⟩
      intro i hi j hj h
      by_cases u : i=x
      · exact Or.inl u
      by_cases v : j=x
      · exact Or.inr (Or.inl v)
      have heq := on i j hi hj h u v
      have hz := edge i hi j hj h
      subst j
      have hiy : i=y := by
        by_contra nn
        have := hstar i (left i i hi hj h) y hy u ne nn
        omega
      exact Or.inr (Or.inr ⟨hiy,hiy⟩)
    · refine ⟨x,Or.inl rfl,?_⟩
      intro i hi j hj hij
      by_cases u : i=x
      · exact Or.inl u
      by_cases v : j=x
      · exact Or.inr (Or.inl v)
      have heq := on i j hi hj hij u v
      subst j
      exact (h ⟨i,hi,u,hij⟩).elim
  have comp := star_composites pos act large subs hs
  have vg := gen V vsub {x+x,x+y} (by
    intro i hi s hss t ht h
    simpa only [mem_insert,mem_singleton] using comp i hi s hss t ht h)
  let R := V.image (fun i => x+i)
  have hr : R.card ≤ V.card := card_image_le
  have ag := gen A (Subset.refl _) (insert (y+y) R) (by
    intro z _ i hi j hj h
    subst z
    have hmem : i+j ∈ A := by assumption
    rcases hs i hi j hj hmem with h|h|⟨h,h'⟩
    · exact mem_insert_of_mem (mem_image.mpr ⟨j,right i j hi hj hmem,by rw [h]⟩)
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,left i j hi hj hmem,by rw [h,add_comm]⟩)
    · exact mem_insert.mpr (Or.inl (by rw [h,h'])))
  rcases hy with h|h
  · subst y
    have hxr : x+x ∈ R := mem_image_of_mem _ hx
    rw [insert_eq_of_mem hxr] at ag
    simp only [insert_eq_of_mem (mem_singleton_self _), card_singleton] at vg
    omega
  · have c1 := card_insert_le (y+y) R
    have c2 := card_insert_le (x+x) ({x+y} : Finset ℕ)
    rw [card_singleton] at c2
    have lim : 2*m ≤ 5*e := by omega
    nlinarith [Nat.mul_le_mul_left q lim, Nat.mul_le_mul_left e h]


/-- The nonzero Apéry elements, presented by the obstruction to subtracting m. -/
private lemma apery_size {S : AddSubmonoid ℕ} {m c : ℕ} (hm : 0 < m)
    (mem : ∀ i, c ≤ i → i ∈ S)
    {A : Finset ℕ} (ha : ∀ i, i ∈ A ↔ 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m) :
    m ≤ A.card+1 := by
  classical
  have sub : Ico 1 m ⊆ A.image (fun i => i%m) := by
    intro r hr
    obtain ⟨rpos,rlt⟩ := mem_Ico.mp hr
    have hex : ∃ a, a ∈ S ∧ a%m = r :=
      ⟨m*c+r, mem _ (by nlinarith), by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rlt]⟩
    obtain ⟨hs,he⟩ := Nat.find_spec hex
    refine mem_image.mpr ⟨Nat.find hex,(ha _).mpr ⟨?_,hs,?_⟩,he⟩
    · by_contra! h
      rw [show Nat.find hex = 0 by omega,Nat.zero_mod] at he
      omega
    · intro j hj eq
      rw [eq, Nat.add_mod_right] at he
      have := Nat.find_min' hex ⟨hj,he⟩
      omega
  have := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at this
  omega

private lemma factors {S : AddSubmonoid ℕ} {m : ℕ} {A : Finset ℕ}
    (ha : ∀ i, i ∈ A ↔ 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m)
    {i j : ℕ} (hi : 0 < i) (his : i ∈ S) (hjs : j ∈ S) (hij : i+j ∈ A) : i ∈ A := by
  refine (ha i).mpr ⟨hi,his,?_⟩
  intro k hk he
  exact ((ha _).mp hij).2.2 (k+j) (add_mem hk hjs) (by omega)

/-- Primitive elements from U together with m give generators. -/
private lemma generator_count {S : AddSubmonoid ℕ} {m c : ℕ}
    (hm : 0 < m) (hms : m ∈ S) (hmin : ∀ i, 0 < i → i ∈ S → m ≤ i)
    (mem : ∀ i, c ≤ i → i ∈ S)
    {A : Finset ℕ} (ha : ∀ i, i ∈ A ↔ 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m)
    (U : Finset ℕ) (hu : U ⊆ A) (R : Finset ℕ)
    (hr : ∀ z ∈ U, ∀ i ∈ A, ∀ j ∈ A, z=i+j → z ∈ R) :
    U.card+1 ≤ S.embeddingDim+R.card := by
  classical
  let G := {x : ℕ | 0 < x ∧ x ∈ S ∧
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a+b}
  have fin : G.Finite := by
    apply (Set.finite_Iio (c+m+1)).subset
    rintro x ⟨_,_,h⟩
    change x < c+m+1
    by_contra! hge
    exact h ⟨m,x-m,hm,by omega,hms,mem _ (by omega),by omega⟩
  have hsub : (↑(insert m (U \ R)) : Set ℕ) ⊆ G := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · refine ⟨hm,hms,?_⟩
      rintro ⟨i,j,hi,hj,his,_,he⟩
      have := hmin i hi his
      omega
    · obtain ⟨hz',hn⟩ := mem_sdiff.mp h
      have hza := hu hz'
      obtain ⟨hpos,hs,_⟩ := (ha _).mp hza
      refine ⟨hpos,hs,?_⟩
      rintro ⟨i,j,hi,hj,his,hjs,rfl⟩
      exact hn (hr _ hz' i (factors ha hi his hjs hza)
        j (factors ha hj hjs his (by rwa [add_comm])) rfl)
  have hnot : m ∉ U \ R := fun h =>
    ((ha m).mp (hu (mem_sdiff.mp h).1)).2.2 0 S.zero_mem (zero_add m).symm
  have bound := Set.ncard_le_ncard hsub fin
  rw [Set.ncard_coe_finset,card_insert_of_notMem hnot] at bound
  have := le_card_sdiff R U
  change U.card+1 ≤ G.ncard+R.card
  omega


/-- Disjoint strings of translates by the multiplicity. -/
private lemma depth_count {S : AddSubmonoid ℕ} {m : ℕ}
    (hm : 0 < m) (hms : m ∈ S) {V : Finset ℕ}
    (hv : ∀ i ∈ V, 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m)
    (d : ℕ → ℕ) (below : ∀ i k, k < d i → i+m*k < S.conductor) :
    d 0 + (∑ i ∈ V, d i) ≤ sporadicCount S := by
  classical
  let T := insert 0 V
  have spec (i : ℕ) (hi : i ∈ T) : i ∈ S ∧ ∀ j ∈ S, i ≠ j+m := by
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨S.zero_mem,fun j _ => by omega⟩
    exact (hv _ h).2
  have sm (k : ℕ) : m*k ∈ S := by
    simpa only [smul_eq_mul,mul_comm] using S.nsmul_mem hms k
  have le (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (k l : ℕ)
      (he : i+m*k = j+m*l) : k ≤ l := by
    by_contra! h
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show l+1 ≤ k by omega)
    apply (spec j hj).2 (i+m*b) (add_mem (spec i hi).1 (sm b))
    rw [hb, mul_add, mul_add, mul_one] at he
    omega
  let F : ℕ → Finset ℕ := fun i => (range (d i)).image (fun k => i+m*k)
  have dis : (T : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    obtain ⟨l,_,he⟩ := mem_image.mp hz'
    have := le i j hi hj k l he.symm
    have := le j i hj hi l k he
    have : k=l := by omega
    subst l
    exact ne (Nat.add_right_cancel he.symm)
  have sub : T.biUnion F ⊆ (range S.conductor).filter (fun i => i ∈ S) := by
    intro z hz
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi'
    exact mem_filter.mpr ⟨mem_range.mpr (below i k (mem_range.mp hk)),
      add_mem (spec i hi).1 (sm k)⟩
  have h0 : 0 ∉ V := fun h => (Nat.lt_irrefl 0) (hv _ h).1
  rw [← sum_insert h0]
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dis]
  apply sum_le_sum
  intro i _
  dsimp [F]
  rw [card_image_of_injective, card_range]
  intro a b he
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)


private lemma pair_insert (a : ℕ) (V : Finset ℕ) (w : ℕ → ℕ) :
    (∑ z ∈ (insert a V).biUnion (fun i => (insert a V).image (fun j => i+j)), w z) ≤
      (∑ i ∈ insert a V, w (a+i)) + ∑ z ∈ V.biUnion (fun i => V.image (fun j => i+j)), w z := by
  let D := V.biUnion fun i => V.image (fun j => i+j)
  let U := (insert a V).image (fun i => a+i)
  have sub : ((insert a V).biUnion fun i => (insert a V).image (fun j => i+j)) ⊆ U ∪ D := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_union_left _ (mem_image_of_mem _ hj)
    rcases mem_insert.mp hj with heq|hj
    · subst j
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_insert_of_mem hi,add_comm _ _⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hj⟩)
  have union := sum_union_inter (s₁ := U) (s₂ := D) (f := w)
  have hbound : ∑ x ∈ U ∪ D, w x ≤ (∑ x ∈ U, w x) + ∑ x ∈ D, w x := by omega
  exact (sum_le_sum_of_subset sub).trans (hbound.trans (Nat.add_le_add_right
    (sum_image_le_of_nonneg (by intros; omega)) _))

/-- Charge each distinct sum once. Counting all unordered pairs, including
the diagonals, charges each depth at most |V|+1 times. -/
private lemma pair_weight (V : Finset ℕ) (w d : ℕ → ℕ)
    (h : ∀ i ∈ V, ∀ j ∈ V, w (i+j) ≤ d i+d j) :
    (∑ z ∈ V.biUnion (fun i => V.image (fun j => i+j)), w z) ≤
      (V.card+1)*(∑ i ∈ V, d i) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a V h0 ih =>
    apply (pair_insert a V w).trans
    have prev := ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have plus := sum_le_sum (h a (mem_insert_self _ _))
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_insert_of_notMem h0,sum_insert h0] at plus
    rw [card_insert_of_notMem h0,sum_insert h0]
    exact (Nat.add_le_add plus prev).trans_eq (by rw [sum_insert h0]; ring)

private lemma remove_top {V : Finset ℕ} (d : ℕ → ℕ) {n : ℕ} (h : V.card = n+1) :
    ∃ x U, V = insert x U ∧ x ∉ U ∧ U.card = n ∧ ∀ i ∈ U, d i ≤ d x := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image V d (card_pos.mp (by omega))
  refine ⟨x,V.erase x,(insert_erase hx).symm,notMem_erase _ _,?_,?_⟩
  · rw [card_erase_of_mem hx,h]; omega
  · exact fun i hi => hmax i (mem_erase.mp hi).2

/-- At five vertices, sort by depth and discard five impossible pairs.
The five pairs involving the largest vertex each cost at most q. -/
private lemma five_weight {V : Finset ℕ} {w d : ℕ → ℕ} {q : ℕ}
    (card : V.card = 5) (hq : 4 ≤ q) (small : ∑ i ∈ V, d i < 2*q)
    (pos : ∀ i ∈ V, 1 ≤ d i) (partners : ∀ i ∈ V, ∃ x ∈ V, q ≤ d i+d x+1)
    (cap : ∀ z, w z ≤ q) (charge : ∀ i ∈ V, ∀ j ∈ V, w (i+j) ≤ d i+d j)
    (zero : ∀ i ∈ V, ∀ j ∈ V, d i+d j+1 < q → w (i+j) = 0) :
    (∑ z ∈ V.biUnion (fun i => V.image (fun j => i+j)), w z) ≤
      5*(∑ i ∈ V, d i) := by
  obtain ⟨f,U,hf,nf,cu,mf⟩ := remove_top d card
  obtain ⟨g,T,hg,ng,ct,mg⟩ := remove_top d cu
  obtain ⟨c,R,hc,nc,cr,mc⟩ := remove_top d ct
  obtain ⟨b,L,hb,nb,cl,mb⟩ := remove_top d cr
  obtain ⟨a,ha⟩ := card_eq_one.mp cl
  have hgf := mf g (by rw [hg]; exact mem_insert_self _ _)
  have hcg := mg c (by rw [hc]; exact mem_insert_self _ _)
  have hbc := mc b (by rw [hb]; exact mem_insert_self _ _)
  have hab := mb a (by rw [ha]; simp)
  have va : a ∈ V := by simp [hf,hg,hc,hb,ha]
  have vb : b ∈ V := by simp [hf,hg,hc,hb]
  have vc : c ∈ V := by simp [hf,hg,hc]
  have vg : g ∈ V := by simp [hf,hg]
  have amin := pos a va
  obtain ⟨t,ht,atop⟩ := partners a va
  have bound : d t ≤ d f := by
    rw [hf] at ht
    rcases mem_insert.mp ht with rfl|ht
    · exact le_rfl
    exact mf t ht
  have hsum : ∑ i ∈ V, d i = d f + (d g + (d c + (d b + d a))) := by
    rw [hf,sum_insert nf,hg,sum_insert ng,hc,sum_insert nc,hb,sum_insert nb,ha,sum_singleton]
  rw [hsum] at small ⊢
  have miss : d b + d c + 1 < q := by omega
  have pa := zero a va a va (by omega)
  have pb := zero b vb a va (by omega)
  have pc := zero b vb b vb (by omega)
  have pd := zero c vc a va (by omega)
  have pe := zero c vc b vb (by omega)
  have pf := charge c vc c vc
  have pg := charge g vg a va
  have ph := charge g vg b vb
  have pi := charge g vg c vc
  have pj := charge g vg g vg
  have one := pair_insert f U w
  rw [sum_insert nf,hg,sum_insert ng,hc,sum_insert nc,hb,sum_insert nb,ha,sum_singleton] at one
  have two := pair_insert g T w
  rw [sum_insert ng,hc,sum_insert nc,hb,sum_insert nb,ha,sum_singleton] at two
  have three := pair_insert c R w
  rw [sum_insert nc,hb,sum_insert nb,ha,sum_singleton] at three
  have four := pair_insert b L w
  rw [sum_insert nb,ha,sum_singleton] at four
  have five : (∑ z ∈ ({a} : Finset ℕ).biUnion (fun i => ({a} : Finset ℕ).image
      (fun j => i+j)), w z) = 0 := by simp [pa]
  subst V; subst U; subst T; subst R; subst L
  have := cap (f+f)
  have := cap (f+g)
  have := cap (f+c)
  have := cap (f+b)
  have := cap (f+a)
  omega

/-- Only sums in the top interval of length mq-c may cost q-1 rather
than q. The entire loss fits into the difference between mq and c. -/
private lemma vertex_budget {V A : Finset ℕ} {m e q c : ℕ} {d : ℕ → ℕ}
    (hq : c ≤ m*q) (hq' : m*q < c+m)
    (upper : ∀ z ∈ A, z < c+m)
    (above : ∀ i, c ≤ i+m*d i)
    (edge : ∀ i ∈ V, ∀ j ∈ V, i+j ∈ A → q ≤ d i+d j+1)
    (cover : m ≤ e+((V.biUnion fun i => V.image (fun j => i+j)) ∩ A).card)
    (bad : e*(q+∑ i ∈ V, d i) < c)
    (few : V.card ≤ 5) (deep : 4 ≤ q) (small : ∑ i ∈ V, d i < 2*q)
    (pos : ∀ i ∈ V, 1 ≤ d i)
    (partners : ∀ i ∈ V, ∃ x ∈ V, q ≤ d i+d x+1) :
    e ≤ V.card ∧ e ≤ 4 := by
  let D := V.biUnion fun i => V.image (fun j => i+j)
  let W := Ico (c+m-(m*q-c)) (c+m)
  let w := fun z => if z ∈ A then (if z ∈ W then q-1 else q) else 0
  have charge (i : ℕ) (hi : i ∈ V) (j : ℕ) (hj : j ∈ V) : w (i+j) ≤ d i+d j := by
    by_cases ha : i+j ∈ A
    · simp only [w,ha,if_true]
      split
      · have := edge i hi j hj ha
        omega
      · rename_i hn
        simp only [W,mem_Ico] at hn
        have := upper _ ha
        have := above i
        have := above j
        by_contra! hh
        have hmul := Nat.mul_le_mul_left m (show d i+d j+1 ≤ q by omega)
        rw [mul_add,mul_add,mul_one] at hmul
        omega
    simp [w,ha]
  have hd : (D ∩ A).card*q ≤ (∑ z ∈ D, w z) + (m*q-c) := by
    have loss : (∑ z ∈ D ∩ A, if z ∈ W then 1 else 0 : ℕ) ≤ m*q-c := by
      rw [sum_ite_mem,sum_const,smul_eq_mul,mul_one]
      have hh : W.card = m*q-c := by dsimp [W]; rw [Nat.card_Ico]; omega
      exact (card_le_card inter_subset_right).trans_eq hh
    rw [← smul_eq_mul, ← sum_const]
    refine le_trans ?_ (Nat.add_le_add (sum_le_sum_of_subset (f := w) (show D ∩ A ⊆ D from inter_subset_left)) loss)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    simp only [w,(mem_inter.mp hi).2,if_true]
    split <;> omega
  have hmul : m*q ≤ (e+(D ∩ A).card)*q := Nat.mul_le_mul_right _ cover
  rw [add_mul] at hmul
  rw [mul_add] at bad
  have strict : e*(∑ i ∈ V, d i) < ∑ z ∈ D, w z := by omega
  have ev : e ≤ V.card := by
    by_contra! lt
    exact (not_lt_of_ge ((pair_weight V w d charge).trans (Nat.mul_le_mul_right _ lt))) strict
  refine ⟨ev,?_⟩
  by_contra! ge
  have cap (z : ℕ) : w z ≤ q := by dsimp [w]; split_ifs <;> omega
  have zero (i : ℕ) (hi : i ∈ V) (j : ℕ) (hj : j ∈ V)
      (h : d i+d j+1 < q) : w (i+j) = 0 := by
    have hh : i+j ∉ A := fun he => (not_lt_of_ge (edge i hi j hj he)) h
    simp [w,hh]
  have bound := five_weight (by omega : V.card = 5) deep small pos partners cap charge zero
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right _ ge))) strict


/- Adapt the dimension-three argument of the merged sibling proof
to omit the two unused inequalities on multiplicity and conductor. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H3.lean
set_option maxHeartbeats 1200000 in
private lemma low_dimension (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (he : S.embeddingDim ≤ 3) : S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  let minimalAtoms (S : AddSubmonoid ℕ) : Set ℕ :=
    {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

  have atom_induction {S : AddSubmonoid ℕ} {P : ℕ → Prop}
      (hzero : P 0) (hatom : ∀ x ∈ minimalAtoms S, P x)
      (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact hzero
      · by_cases hdec : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
        · obtain ⟨u, v, hu, hv, hus, hvs, rfl⟩ := hdec
          exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
        · exact hatom x ⟨hxpos, hx, hdec⟩

  have nsmul_mem_nat {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
    simpa [nsmul_eq_mul] using S.nsmul_mem ha k

  let isPeak (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
    f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

  have conductor_le_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
      (P : Finset ℕ) (hP : ∀ f, isPeak S f → f ∈ P) :
      S.conductor ≤ (P.card + 1) * sporadicCount S := by
    let A := (Finset.range S.conductor).filter (· ∈ S)
    let G := (Finset.range S.conductor).filter (· ∉ S)
    have hlt_cond : ∀ x : ℕ, x ∉ S → x < S.conductor :=
      fun x hx => lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
    have hsub : G ⊆ (P ×ˢ A).image fun pa => pa.1 - pa.2 := by
      intro g hg
      have hg_mem := Finset.mem_filter.mp hg
      have hg_not : g ∉ S := hg_mem.2
      let C := (Finset.range (S.conductor + 1)).filter fun s => s ∈ S ∧ g + s ∉ S
      have h0C : 0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), S.zero_mem, by simpa using hg_not⟩
      let m := C.max' ⟨0, h0C⟩
      have hm_prop := (Finset.mem_filter.mp (C.max'_mem ⟨0, h0C⟩)).2
      have hmS : m ∈ S := hm_prop.1
      have hgm_not : g + m ∉ S := hm_prop.2
      have hgm_lt : g + m < S.conductor := hlt_cond (g + m) hgm_not
      have hpeak : isPeak S (g + m) := by
        refine ⟨hgm_not, fun s hs hspos => ?_⟩
        by_contra hbad
        have hlt' : g + (m + s) < S.conductor := by
          rw [← Nat.add_assoc]
          exact hlt_cond _ hbad
        have hmsC : m + s ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), S.add_mem hmS hs, by rwa [← Nat.add_assoc]⟩
        have hle := C.le_max' (m + s) hmsC
        omega
      have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmS⟩
      exact Finset.mem_image.mpr ⟨(g + m, m), Finset.mem_product.mpr ⟨hP _ hpeak, hmA⟩, by omega⟩
    have hG_le : G.card ≤ P.card * A.card :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product P A).le)
    have hsum : A.card + G.card = S.conductor := by
      simpa [A, G] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
    change S.conductor ≤ (P.card + 1) * A.card
    rw [Nat.add_mul, Nat.one_mul]
    omega

  have coeff_first_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
      (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (heq : f + a = k * a + z) : k = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_mul] at heq
      have hf_eq : f = k * a + z := by omega
      exact absurd (hf_eq ▸ S.add_mem (nsmul_mem_nat ha k) hz) hf

  let isCorner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
    D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)

  let isNotch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
    ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

  have corner_finset_card_le_two (D : ℕ → ℕ → Prop)
      (hdown : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
      (hnotch_uniq : ∀ {i j k l}, isNotch D i j → isNotch D k l → i = k) :
      ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, isCorner D i j → (i, j) ∈ T := by
    have hcol : ∀ {i j l}, isCorner D i j → isCorner D i l → j = l := by
      intro i j l hij hil
      exact le_antisymm
        (not_lt.mp fun hlt => hil.2.2 (hdown le_rfl hlt hij.1))
        (not_lt.mp fun hlt => hij.2.2 (hdown le_rfl hlt hil.1))
    have hstep : ∀ {i j k l}, isCorner D i j → isCorner D k l → i < k → ∃ u, isNotch D i u := by
      intro i j k l hij hkl hik
      have hex : ∃ u, ¬ D (i + 1) u := ⟨j, hij.2.1⟩
      let u₀ := Nat.find hex
      have hu₀ : ¬ D (i + 1) u₀ := Nat.find_spec hex
      have hu₀_pos : 0 < u₀ :=
        Nat.pos_of_ne_zero fun h0 => hu₀ (h0 ▸ hdown hik (Nat.zero_le _) hkl.1)
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hu₀_pos.ne'
      have hDu : D (i + 1) u := of_not_not (Nat.find_min hex (by omega))
      have hju : u + 1 ≤ j := by
        have := Nat.find_min' hex hij.2.1
        omega
      refine ⟨u, by simpa [hu] using hu₀, hdown le_rfl hju hij.1, hDu⟩
    by_cases hex : ∃ i j, isCorner D i j
    · let i₀ := Nat.find hex
      obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
      have hmin : ∀ {k l}, isCorner D k l → i₀ ≤ k := fun hk => Nat.find_min' hex ⟨_, hk⟩
      by_cases hnext : ∃ k l, i₀ < k ∧ isCorner D k l
      · obtain ⟨k, l, hik, hkl⟩ := hnext
        obtain ⟨u₀, hu₀⟩ := hstep hj₀ hkl hik
        have hmax : ∀ {s w}, isCorner D s w → s ≤ k := by
          intro s w hsw
          by_contra hks
          obtain ⟨u₁, hu₁⟩ := hstep hkl hsw (not_le.mp hks)
          exact hik.ne (hnotch_uniq hu₀ hu₁)
        refine ⟨{(i₀, j₀), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hsw => ?_⟩
        by_cases hsi : s = i₀
        · subst s
          simp [hcol hj₀ hsw]
        · have his : i₀ < s := lt_of_le_of_ne (hmin hsw) (Ne.symm hsi)
          have hsk : s = k := by
            by_contra hsk'
            have hlt : s < k := lt_of_le_of_ne (hmax hsw) hsk'
            obtain ⟨u₁, hu₁⟩ := hstep hsw hkl hlt
            exact his.ne (hnotch_uniq hu₀ hu₁)
          subst s
          simp [hcol hkl hsw]
      · refine ⟨{(i₀, j₀)}, by simp, fun s w hsw => ?_⟩
        have hsi : s = i₀ := by
          by_contra hne
          exact hnext ⟨s, w, lt_of_le_of_ne (hmin hsw) (Ne.symm hne), hsw⟩
        subst s
        simp [hcol hj₀ hsw]
    · exact ⟨∅, by simp, fun i j hij => False.elim (hex ⟨i, j, hij⟩)⟩

  let stdPair (a b c i j : ℕ) : Prop :=
    ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

  have stdPair_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
      (h : stdPair a b c k l) : stdPair a b c i j := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
    rintro ⟨t, u, v, heq, ht⟩
    exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

  have stdPair_notch_unique {a b c i j k l : ℕ}
      (h : isNotch (stdPair a b c) i j) (h' : isNotch (stdPair a b c) k l) : i = k := by
    have hmult : ∀ {x y : ℕ}, isNotch (stdPair a b c) x y →
        ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
      intro x y hn
      obtain ⟨t, u, v, heq, ht⟩ := Classical.not_not.mp hn.1
      cases u with
      | succ u =>
        exact False.elim (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at heq ⊢; omega, by omega⟩)
      | zero =>
        cases v with
        | zero => exact ⟨t, by simpa using heq⟩
        | succ v =>
          exact False.elim (hn.2.2 ⟨t, 0, v,
            by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at heq ⊢; omega, by omega⟩)
    have hnotlt : ∀ {x y z w : ℕ}, isNotch (stdPair a b c) x y →
        isNotch (stdPair a b c) z w → x < z → False := by
      intro x y z w hx hz hxz
      have hwy : w < y := by
        by_contra! hle
        exact hx.1 (stdPair_down (by omega) (by omega) hz.2.1)
      obtain ⟨t, ht⟩ := hmult hx
      obtain ⟨s, hs⟩ := hmult hz
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
      have hbal : p * b + t * a = q * c + s * a := by
        rw [hp] at hs
        rw [hq] at ht
        simp only [Nat.add_mul, Nat.one_mul] at ht hs
        omega
      have hpb := stdPair_down (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
      have hqc := stdPair_down (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
      by_cases hts : t ≤ s
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        rw [Nat.add_mul] at hbal
        exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
        rw [hd, Nat.add_mul] at hbal
        exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega,
          Or.inl (by omega)⟩
    exact le_antisymm (not_lt.mp (hnotlt h' h)) (not_lt.mp (hnotlt h h'))

  change (minimalAtoms S).ncard ≤ 3 at he
  change S.conductor ≤ (minimalAtoms S).ncard * sporadicCount S
  have hfin : (minimalAtoms S).Finite := by
    refine (Set.finite_Iio (2 * S.conductor + 2)).subset fun x hx => Set.mem_Iio.mpr ?_
    by_contra! hle
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  have hne : (minimalAtoms S).ncard ≠ 0 := by
    intro h0
    have hempty := (Set.ncard_eq_zero hfin).mp h0
    have hzero : S.conductor + 1 = 0 := atom_induction (P := (· = 0)) rfl
      (fun _ hx => by simp [hempty] at hx) (fun _ _ hu hv => by omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (minimalAtoms S).ncard = 1 ∨ (minimalAtoms S).ncard = 2 ∨
      (minimalAtoms S).ncard = 3 by omega) with h | h | h <;> rw [h]
  · obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp h
    have ha : a ∈ minimalAtoms S := by simp [ha_eq]
    have hdiv : ∀ x ∈ S, a ∣ x := atom_induction (dvd_zero a)
      (fun t ht => by
        have hta : t = a := by simpa [ha_eq] using ht
        exact hta ▸ dvd_refl a)
      (fun _ _ => dvd_add)
    simpa using conductor_le_peaks hS ∅ fun f hf => by
      exfalso
      obtain ⟨k, hk⟩ := Nat.dvd_add_self_right.mp (hdiv _ (hf.2 a ha.2.1 ha.1))
      have hfk : f = k * a := by rw [hk, mul_comm]
      exact hf.1 (hfk ▸ nsmul_mem_nat ha.2.1 k)
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.mp h
    have ha : a ∈ minimalAtoms S := by simp [hab]
    have hb : b ∈ minimalAtoms S := by simp [hab]
    have hgen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := by
      refine atom_induction ⟨0, 0, by simp⟩ ?_ ?_
      · intro x hx
        rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      · rintro _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩
        exact ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    have hrep : ∀ x, isPeak S x → ∃ i, x + a = i * b := by
      intro x hx
      obtain ⟨k, i, heq⟩ := hgen _ (hx.2 _ ha.2.1 ha.1)
      have hk0 := coeff_first_zero hx.1 ha.2.1 (nsmul_mem_nat hb.2.1 i) heq
      exact ⟨i, by simpa [hk0] using heq⟩
    have huniq : ∀ {x y}, isPeak S x → isPeak S y → x ≤ y := by
      intro x y hx hy
      obtain ⟨i, hi⟩ := hrep x hx
      obtain ⟨j, hj⟩ := hrep y hy
      by_contra! hlt
      have hji : j ≤ i := not_lt.mp fun hij => by
        have := Nat.mul_le_mul_right b hij.le
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [Nat.add_mul] at hi
      have hxd : x = y + d * b := by omega
      exact hx.1 (hxd ▸ hy.2 (d * b) (nsmul_mem_nat hb.2.1 d) (by omega))
    simpa using conductor_le_peaks hS {sInf {x | isPeak S x}} fun g hg =>
      Finset.mem_singleton.mpr (le_antisymm
        (huniq hg (Nat.sInf_mem (s := {x | isPeak S x}) ⟨g, hg⟩))
        (Nat.sInf_le hg))
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.mp h
    have ha : a ∈ minimalAtoms S := by simp [habc]
    have hb : b ∈ minimalAtoms S := by simp [habc]
    have hc : c ∈ minimalAtoms S := by simp [habc]
    have hgen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := by
      refine atom_induction ⟨0, 0, 0, by simp⟩ ?_ ?_
      · intro x hx
        rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, by simp⟩
        · exact ⟨0, 0, 1, by simp⟩
      · rintro _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩
        exact ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    obtain ⟨T, hTcard, hT⟩ := corner_finset_card_le_two (stdPair a b c) stdPair_down stdPair_notch_unique
    let val : ℕ × ℕ → ℕ := fun p => p.1 * b + p.2 * c - a
    have hpk := conductor_le_peaks hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, heq⟩ := hgen _ (hf.2 _ ha.2.1 ha.1)
        rw [Nat.add_assoc] at heq
        have hk0 := coeff_first_zero hf.1 ha.2.1
          (S.add_mem (nsmul_mem_nat hb.2.1 i) (nsmul_mem_nat hc.2.1 j)) heq
        exact ⟨i, j, by simpa [hk0] using heq⟩
      let i := Nat.find hex
      obtain ⟨j, heq⟩ := Nat.find_spec hex
      change f + a = i * b + j * c at heq
      have hbad : ∀ x ∈ minimalAtoms S, ∀ p q, p * b + q * c = f + a + x → ¬ stdPair a b c p q := by
        intro x hx p q hsum hstd
        obtain ⟨t, u, v, eqn⟩ := hgen _ (hf.2 _ hx.2.1 hx.1)
        exact hstd ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩
      have hcor : isCorner (stdPair a b c) i j := by
        refine ⟨?_, hbad b hb _ _ (by simp only [Nat.succ_mul]; omega),
          hbad c hc _ _ (by simp only [Nat.succ_mul]; omega)⟩
        rintro ⟨t, u, v, eqn, ht⟩
        rw [Nat.add_assoc] at eqn
        have ht0 := coeff_first_zero hf.1 ha.2.1
          (S.add_mem (nsmul_mem_nat hb.2.1 u) (nsmul_mem_nat hc.2.1 v)) (heq.trans eqn)
        have hmin := Nat.find_min' hex ⟨v, by simpa [ht0] using heq.trans eqn⟩
        omega
      exact Finset.mem_image.mpr ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    have hcard_img : (T.image val).card + 1 ≤ 3 := by
      have hci : (T.image val).card ≤ T.card := Finset.card_image_le
      omega
    exact hpk.trans (Nat.mul_le_mul_right _ hcard_img)

open scoped Classical

/-- Dimension four with exactly four active vertices. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3*m < S.conductor → 2*S.embeddingDim < m → m ≤ 3*S.embeddingDim →
    S.embeddingDim = 4 →
    let A := (range (S.conductor+m)).filter fun i =>
      0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m
    let V := A.filter fun i => ∃ j ∈ A, i+j ∈ A
    V.card = 4 →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Dimension four with exactly five active vertices. -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3*m < S.conductor → 2*S.embeddingDim < m → m ≤ 3*S.embeddingDim →
    S.embeddingDim = 4 →
    let A := (range (S.conductor+m)).filter fun i =>
      0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m
    let V := A.filter fun i => ∃ j ∈ A, i+j ∈ A
    V.card = 5 → S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 → OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 S hS hc he he'
  let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  let c := S.conductor
  let e := S.embeddingDim
  change 3*m < c at hc
  change 2*e < m at he
  change m ≤ 3*e at he'
  have mem : ∀ i, c ≤ i → i ∈ S := fun _ h => hS.mem_of_conductor_le h
  have ne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨c, by omega, mem c le_rfl⟩
  obtain ⟨hm,hms⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem ne
  have hmin : ∀ i, 0 < i → i ∈ S → m ≤ i := fun _ hi h => Nat.sInf_le ⟨hi,h⟩
  let A := (range (c+m)).filter fun i => 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m
  let V := A.filter fun i => ∃ j ∈ A, i+j ∈ A
  have ha (i : ℕ) : i ∈ A ↔ 0 < i ∧ i ∈ S ∧ ∀ j ∈ S, i ≠ j+m := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr ?_,h⟩⟩
    by_contra! hh
    exact h.2.2 (i-m) (mem _ (by omega)) (by omega)
  have upper (i : ℕ) (hi : i ∈ A) : i < c+m := mem_range.mp (mem_filter.mp hi).1
  have av (i : ℕ) : i ∈ V ↔ i ∈ A ∧ ∃ j ∈ A, i+j ∈ A := mem_filter
  have pos (i : ℕ) (hi : i ∈ A) := ((ha i).mp hi).1
  have ins (i : ℕ) (hi : i ∈ A) := ((ha i).mp hi).2.1
  have sub : V ⊆ A := fun i hi => ((av i).mp hi).1
  have subs (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ A) (k : ℕ) (hk : k ∈ A)
      (h : i+j+k ∈ A) : j+k ∈ A :=
    factors ha (Nat.add_pos_left (pos j hj) _) (add_mem (ins j hj) (ins k hk))
      (ins i hi) (by rwa [show j+k+i = i+j+k by omega])
  have am := apery_size hm mem ha
  have gen := generator_count hm hms hmin mem ha
  have hex (i : ℕ) : ∃ k : ℕ, c ≤ i+m*k := ⟨c,by nlinarith⟩
  let d := fun i => Nat.find (hex i)
  have above (i : ℕ) : c ≤ i+m*d i := Nat.find_spec (hex i)
  have below (i k : ℕ) (h : k < d i) : i+m*k < c := lt_of_not_ge (Nat.find_min (hex i) h)
  let q := d 0
  have hq : c ≤ m*q := by simpa [q] using above 0
  have hq' : m*q < c+m := by
    have hpos : 0 < q := by
      by_contra! hh
      rw [show q=0 by omega,mul_zero] at hq
      omega
    have l := below 0 (q-1) (show q-1 < q by omega)
    rw [show q = q-1+1 by omega, Nat.mul_succ]
    omega
  have dp (i : ℕ) (hi : i ∈ V) : 1 ≤ d i := by
    obtain ⟨_,j,hj,h⟩ := (av i).mp hi
    have := upper _ h
    have := hmin j (pos j hj) (ins j hj)
    have H := above i
    by_contra! hh
    rw [show d i = 0 by omega,mul_zero] at H
    omega
  have edge (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ A) (h : i+j ∈ A) :
      q ≤ d i+d j+1 := by
    have := upper _ h
    have := above i
    have := above j
    by_contra! lt
    have H := Nat.mul_le_mul_left m (show d i+d j+2 ≤ q by omega)
    rw [mul_add,mul_add] at H
    omega
  have cnt : q + (∑ i ∈ V, d i) ≤ sporadicCount S :=
    depth_count hm hms (fun i hi => (ha i).mp (sub hi)) d below
  by_contra! hbad
  have bad : e*(q+∑ i ∈ V, d i) < c := lt_of_le_of_lt (Nat.mul_le_mul_left e cnt) hbad
  have bad' : e*(q+∑ i ∈ V, d i) < m*q := bad.trans_le hq
  have small : ∑ i ∈ V, d i < 2*q := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right q he', Nat.mul_le_mul_left e hh]
  have few := few_vertices am he bad' small pos dp av subs edge gen
  let D := V.biUnion fun i => V.image (fun j => i+j)
  have cover : m ≤ e+(D ∩ A).card := by
    refine am.trans (gen A (Subset.refl _) (D ∩ A) ?_)
    intro z hz i hi j hj eq
    subst z
    have vi := (av i).mpr ⟨hi,j,hj,hz⟩
    have vj := (av j).mpr ⟨hj,i,hi,by rwa [add_comm]⟩
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,vi,mem_image_of_mem _ vj⟩,hz⟩
  have deep : 4 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show q ≤ 3 by omega)
    omega
  have partners (i : ℕ) (hi : i ∈ V) : ∃ x ∈ V, q ≤ d i+d x+1 := by
    obtain ⟨hi',j,hj,h⟩ := (av i).mp hi
    exact ⟨j,(av j).mpr ⟨hj,i,hi',by rwa [add_comm]⟩,edge i hi' j hj h⟩
  obtain ⟨ev,low⟩ := vertex_budget hq hq' upper above
    (fun i hi j hj => edge i (sub hi) j (sub hj)) cover bad few deep small dp partners
  have eq4 : e = 4 := by
    by_contra hn
    exact (not_le_of_gt hbad) (low_dimension S hS (by change e ≤ 3; omega))
  by_cases four : V.card ≤ 4
  · have eq : V.card = 4 := by omega
    exact (not_le_of_gt hbad) (h1 S hS hc he he' eq4 eq)
  · have eq : V.card = 5 := by omega
    exact (not_le_of_gt hbad) (h2 S hS hc he he' eq4 eq)

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H2_R1
