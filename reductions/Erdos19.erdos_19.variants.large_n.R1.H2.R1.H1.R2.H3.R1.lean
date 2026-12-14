import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2
import Mathlib

/-! # Pairing outside blocks in the large-block case of Erdős 19 -/
-- Credit: @kumagi

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2_H3_R1

open Finset Filter

/- Write U for the points off the distinguished block and u for its size.
A pairwise intersecting family of blocks with at least two points in U
has at most u + floor(sqrt(u)) + 1 members. Pairing disjoint blocks therefore
saves enough colors to apply the extension theorem of the parent reduction
even when the number of outside blocks substantially exceeds the palette.
-/

/-- A purely finite coloring step, proved below in pair_color. -/
def H1 : Prop :=
  ∀ {n : ℕ} (V : Finset (Finset (Fin n))) (q c : ℕ),
    (∀ F ⊆ V, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) → F.card ≤ c) →
    V.card + c ≤ 2*q+1 →
    ∃ f : V → Fin q, ∀ A B : V, A ≠ B → (A.val ∩ B.val).Nonempty → f A ≠ f B

lemma clique_cap (u t d v : ℕ) (ht : u ≤ t*(t+2)) (hd : t+2 ≤ d) (hdu : d ≤ u)
    (hbig : t+3 ≤ d ∨ u ≤ t*(t+1))
    (hp : (v-d)*(d-1)*(d-2) ≤ u*(u-1)) : v ≤ u+t+1 := by
  have ht0 : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    subst t
    simp at ht
    omega
  by_cases he : d = t+2
  · have hu : u ≤ (d-1)*(d-2) := by
      rw [show d-1 = t+1 by omega,show d-2 = t by omega,mul_comm]
      exact hbig.resolve_left (by omega)
    rw [mul_assoc] at hp
    have hh := (Nat.mul_le_mul_left (v-d) hu).trans hp
    rw [mul_comm u (u-1)] at hh
    have := Nat.le_of_mul_le_mul_right hh (by omega)
    omega
  have h1 : (u+t+1-d)*(d-2) ≥ (u-2)*(t+1) := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ u+t+1-d by omega)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ d-2 by omega)
    rw [hx,hy]
    nlinarith [Nat.mul_le_mul_left (t+1) (show u-2 ≤ t+1+x+y by omega)]
  have h2 : u*(u-1) ≤ (u-2)*(t+1)*(t+2) := by
    have ha := Nat.mul_le_mul_left (u-2) ht
    have hb := Nat.mul_le_mul_left (u-2) (show 3 ≤ t+2 by omega)
    have hc := Nat.mul_le_mul_left u (show u-1 = u-2+1 by omega).le
    have hslack : u ≤ (u-2)*3 := by omega
    nlinarith
  have h3 : (v-d)*(d-2)*(d-1) ≤ (u+t+1-d)*(d-2)*(d-1) := by
    rw [mul_right_comm (v-d)]
    exact hp.trans (h2.trans (Nat.mul_le_mul h1 (by omega)))
  have := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h3 (by omega)) (by omega)
  omega

lemma pack {n : ℕ} (V : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (hlin : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → (a ∩ b).card ≤ 1)
    (s : ℕ) (hmin : ∀ a ∈ V, s ≤ (a ∩ U).card) :
    V.card*s*(s-1) ≤ U.card*(U.card-1) := by
  let P (a : Finset (Fin n)) := (a ∩ U).offDiag
  have hd : (V : Set (Finset (Fin n))).PairwiseDisjoint P := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨ha₁,ha₂,hne⟩ := mem_offDiag.mp za
    obtain ⟨hb₁,hb₂,_⟩ := mem_offDiag.mp zb
    exact hne (card_le_one_iff.mp (hlin a ha b hb hab)
      (mem_inter.mpr ⟨(mem_inter.mp ha₁).1,(mem_inter.mp hb₁).1⟩)
      (mem_inter.mpr ⟨(mem_inter.mp ha₂).1,(mem_inter.mp hb₂).1⟩))
  have hs : V.biUnion P ⊆ U.offDiag :=
    biUnion_subset.mpr fun _ _ => offDiag_mono inter_subset_right
  calc
    V.card*s*(s-1) = ∑ _a ∈ V, s*(s-1) := by simp [mul_assoc]
    _ ≤ ∑ a ∈ V, (P a).card := by
      apply sum_le_sum
      intro a ha
      dsimp [P]
      rw [offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul (hmin a ha) (Nat.sub_le_sub_right (hmin a ha) _)
    _ = (V.biUnion P).card := (card_biUnion hd).symm
    _ ≤ U.offDiag.card := card_le_card hs
    _ ≤ U.card*(U.card-1) := by rw [offDiag_card, Nat.mul_sub_one]

lemma hits {n : ℕ} (V : Finset (Finset (Fin n))) (A : Finset (Fin n)) (k : ℕ)
    (h : ∀ e ∈ V, (e ∩ A).Nonempty)
    (hd : ∀ x ∈ A, (V.filter fun e => x ∈ e).card ≤ k) :
    V.card ≤ A.card*k := by
  rw [← mul_one V.card]
  apply card_mul_le_card_mul (fun (e : Finset (Fin n)) x => x ∈ e) _ hd
  intro e he
  obtain ⟨x,hx⟩ := h e he
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩⟩

lemma star_hits {n : ℕ} (V : Finset (Finset (Fin n))) (x : Fin n) (A : Finset (Fin n))
    (hlin : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → (a ∩ b).card ≤ 1)
    (hx : x ∉ A) (hh : ∀ e ∈ V, x ∈ e → (e ∩ A).Nonempty) :
    (V.filter fun e => x ∈ e).card ≤ A.card := by
  have h := hits (V.filter fun e => x ∈ e) A 1
    (fun e he => hh e (mem_filter.mp he).1 (mem_filter.mp he).2) (by
      intro y hy
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,hya⟩ := mem_filter.mp ha
      obtain ⟨hb,hyb⟩ := mem_filter.mp hb
      obtain ⟨ha,hxa⟩ := mem_filter.mp ha
      obtain ⟨hb,hxb⟩ := mem_filter.mp hb
      by_contra hne
      have hxy : x = y := card_le_one_iff.mp (hlin a ha b hb hne)
        (mem_inter.mpr ⟨hxa,hxb⟩) (mem_inter.mpr ⟨hya,hyb⟩)
      exact hx (hxy.symm ▸ hy))
  simpa using h

/-- With a high-degree point, pack outside pairs from the lines missing it.
Otherwise count incidences on a short line or on all outside points. -/
lemma clique_bound {n : ℕ} (V : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (hlin : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → (a ∩ b).card ≤ 1)
    (hmin : ∀ a ∈ V, 2 ≤ (a ∩ U).card)
    (hmax : ∀ a ∈ V, a.card ≤ (a ∩ U).card + 1)
    (hc : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → (a ∩ b).Nonempty) :
    V.card ≤ U.card + U.card.sqrt + 1 := by
  let t := U.card.sqrt
  have ht : U.card ≤ t*(t+2) := by
    have h : U.card < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    nlinarith
  by_cases h : ∃ x : Fin n, t+2 ≤ (V.filter fun e => x ∈ e).card ∧
      (t+3 ≤ (V.filter fun e => x ∈ e).card ∨ U.card ≤ t*(t+1))
  · obtain ⟨x,hx,hbig⟩ := h
    let d := (V.filter fun e => x ∈ e).card
    have hdu : d ≤ U.card := by
      apply le_trans _ (card_le_card (erase_subset x U))
      apply star_hits V x _ hlin (notMem_erase _ _)
      intro e he _
      have : ((e ∩ U).erase x).Nonempty := by
        have h1 := hmin e he
        by_cases h2 : x ∈ e ∩ U
        · apply card_pos.mp
          rw [card_erase_of_mem h2]
          omega
        · rw [erase_eq_of_notMem h2]
          exact card_pos.mp (by omega)
      obtain ⟨y,hy⟩ := this
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      obtain ⟨he',hu'⟩ := mem_inter.mp hy
      exact ⟨y,mem_inter.mpr ⟨he',mem_erase.mpr ⟨hne,hu'⟩⟩⟩
    let W := V.filter fun e => x ∉ e
    have hW : W ⊆ V := filter_subset _ _
    have hcard : W.card = V.card - d := by
      have : d + W.card = V.card := card_filter_add_card_filter_not (fun e => x ∈ e)
      omega
    apply clique_cap U.card t d V.card ht hx hdu hbig
    rw [← hcard, show d-2 = d-1-1 by omega]
    apply pack W U (fun a ha b hb => hlin a (hW ha) b (hW hb))
    intro a ha
    obtain ⟨ha,hxa⟩ := mem_filter.mp ha
    have ha' : d ≤ a.card := by
      apply star_hits V x a hlin hxa
      intro e he hxe
      exact hc e he a ha (fun eq => hxa (eq ▸ hxe))
    have := hmax a ha
    omega
  have hd : ∀ x : Fin n, (V.filter fun e => x ∈ e).card ≤ t+2 := by
    intro x
    by_contra! hx
    exact h ⟨x,by omega,Or.inl hx⟩
  by_cases hs : ∃ a ∈ V, (a ∩ U).card ≤ t
  · obtain ⟨a,ha,hs⟩ := hs
    have hi : ∀ e ∈ V.erase a, (e ∩ a).Nonempty := by
      intro e he
      exact hc e (mem_erase.mp he).2 a ha (mem_erase.mp he).1
    have step (k : ℕ) (hk : ∀ x : Fin n, (V.filter fun e => x ∈ e).card ≤ k+1) :
        V.card ≤ (t+1)*k+1 := by
      have hb := hits (V.erase a) a k hi (by
        intro x hx
        have he := card_erase_add_one (show a ∈ V.filter fun e => x ∈ e from
          mem_filter.mpr ⟨ha,hx⟩)
        rw [filter_erase]
        have := hk x
        omega)
      have hh := hb.trans (Nat.mul_le_mul_right k (show a.card ≤ t+1 by
        have := hmax a ha
        omega))
      have := card_erase_add_one ha
      omega
    change V.card ≤ U.card + t + 1
    by_cases hu : U.card ≤ t*(t+1)
    · have hbound := step t (by
        intro x
        by_contra! hx
        exact h ⟨x,hx,Or.inr hu⟩)
      have hsq : t*t ≤ U.card := Nat.sqrt_le _
      nlinarith
    · have := step (t+1) hd
      nlinarith
  push Not at hs
  have hh : V.card*(t+1) ≤ U.card*(t+2) := by
    apply card_mul_le_card_mul (fun (a : Finset (Fin n)) x => x ∈ a) _ (fun x _ => hd x)
    intro a ha
    change t+1 ≤ (U.filter fun x => x ∈ a).card
    rw [show (U.filter fun x => x ∈ a) = a ∩ U by ext; simp [and_comm]]
    exact hs a ha
  change V.card ≤ U.card + t + 1
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t+1)
  nlinarith

lemma pair_color : H1 := by
  intro n V q c
  induction q generalizing V with
  | zero =>
    intro h hs
    have he : V.card = 0 := by
      by_contra hn
      obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
      have hc := h {A} (singleton_subset_iff.mpr ha) (by
        intro a ha b hb hne
        exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
      rw [card_singleton] at hc
      omega
    exact ⟨fun a => Fin.cast he (V.equivFin a), fun a => (Fin.elim0 (Fin.cast he (V.equivFin a)))⟩
  | succ q ih =>
    intro h hs
    by_cases hcl : ∀ A ∈ V, ∀ B ∈ V, A ≠ B → (A ∩ B).Nonempty
    · have hc := h V (Subset.refl _) hcl
      have hq : V.card ≤ q+1 := by omega
      refine ⟨fun a => Fin.castLE hq (V.equivFin a), ?_⟩
      intro a b hne _ heq
      exact hne (V.equivFin.injective (Fin.ext (congrArg (@Fin.val (q+1)) heq)))
    push Not at hcl
    obtain ⟨A,hA,B,hB,hab,hd⟩ := hcl
    let W := (V.erase A).erase B
    have hW : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
    have hw : W.card + c ≤ 2*q+1 := by
      have := card_erase_add_one hA
      have : W.card + 1 = (V.erase A).card := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hab,hB⟩)
      omega
    obtain ⟨g,hg⟩ := ih W (fun F hF => h F (hF.trans hW)) hw
    let f (a : V) : Fin (q+1) := if ha : a.val ∈ W then (g ⟨a.val,ha⟩).succ else 0
    have hrem (a : V) (ha : a.val ∉ W) : a.val = A ∨ a.val = B := by
      by_contra! hn
      exact ha (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,a.property⟩⟩)
    refine ⟨f, ?_⟩
    intro a b hne hmeet heq
    have hdiff : a.val ≠ b.val := fun e => hne (Subtype.ext e)
    by_cases ha : a.val ∈ W <;> by_cases hb : b.val ∈ W
    · dsimp [f] at heq
      rw [dif_pos ha,dif_pos hb] at heq
      exact hg ⟨a.val,ha⟩ ⟨b.val,hb⟩ (fun e => hdiff (Subtype.mk.inj e)) hmeet
        (Fin.succ_injective q heq)
    · simp [f,ha,hb] at heq
    · simp [f,ha,hb] at heq
      exact Fin.succ_ne_zero _ heq.symm
    · rcases hrem a ha with ea|ea <;> rcases hrem b hb with eb|eb
      · exact hdiff (ea.trans eb.symm)
      · rw [ea,eb] at hmeet
        exact hmeet.ne_empty hd
      · rw [ea,eb,inter_comm] at hmeet
        exact hmeet.ne_empty hd
      · exact hdiff (ea.trans eb.symm)

/-- Extract an obstruction to coloring inside the outside family. -/
lemma obstruction {n q c : ℕ} (V : Finset (Finset (Fin n))) (hp : H1)
    (hcl : ∀ F ⊆ V, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) → F.card ≤ c)
    (hbad : ¬ ∃ f : V → Fin q, ∀ A B : V, A ≠ B → (A.val ∩ B.val).Nonempty → f A ≠ f B) :
    ∃ W ⊆ V, W.Nonempty ∧
      (∃ F ⊆ W, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) ∧
        2*q+1 < W.card + F.card ∧ F.card ≤ c) ∧
      ∀ A ∈ W, q ≤ ((W.erase A).filter (fun B => (A ∩ B).Nonempty)).card := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have hv : V.Nonempty := by
      by_contra h
      have hx (a : V) : False := h ⟨a.val,a.property⟩
      exact hbad ⟨fun a => (hx a).elim,fun a => (hx a).elim⟩
    by_cases h : ∀ A ∈ V, q ≤ ((V.erase A).filter (fun B => (A ∩ B).Nonempty)).card
    · refine ⟨V,Subset.refl _,hv,?_,h⟩
      by_cases hlarge : 2*q+1 < V.card
      · exact ⟨∅,empty_subset _,by simp,by simpa using hlarge,by simp⟩
      by_contra hno
      apply hbad
      apply hp V q (2*q+1-V.card) _ (by omega)
      intro F hF hf
      by_contra! hlt
      exact hno ⟨F,hF,hf,by omega,hcl F hF hf⟩
    push Not at h
    obtain ⟨A,ha,haq⟩ := h
    have ht : V.erase A ⊂ V := erase_ssubset ha
    suffices hu : ¬ ∃ f : (V.erase A) → Fin q, ∀ a b : (V.erase A),
        a ≠ b → (a.val ∩ b.val).Nonempty → f a ≠ f b by
      obtain ⟨W,hw,hw'⟩ := ih _ ht (fun F hf => hcl F (hf.trans ht.1)) hu
      exact ⟨W,hw.trans ht.1,hw'⟩
    rintro ⟨f,hf⟩
    let N := (V.erase A).filter fun B => (A ∩ B).Nonempty
    let used := N.attach.image fun b => f ⟨b.val,(mem_filter.mp b.property).1⟩
    have hlt : used.card < (univ : Finset (Fin q)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (le_of_eq card_attach)) haq
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have havoid (b : V.erase A) (hm : (A ∩ b.val).Nonempty) : x ≠ f b := by
      intro he
      apply hx
      exact mem_image.mpr ⟨⟨b.val,mem_filter.mpr ⟨b.property,hm⟩⟩,mem_attach _ _,he.symm⟩
    apply hbad
    refine ⟨fun a => if h : a.val = A then x else f ⟨a.val,mem_erase.mpr ⟨h,a.property⟩⟩,?_⟩
    intro a b hne hm
    dsimp only
    by_cases ea : a.val = A <;> by_cases eb : b.val = A
    · exact (hne (Subtype.ext (ea.trans eb.symm))).elim
    · rw [dif_pos ea,dif_neg eb]
      rw [ea] at hm
      exact havoid _ hm
    · rw [dif_neg ea,dif_pos eb]
      rw [eb,inter_comm] at hm
      exact Ne.symm (havoid _ hm)
    · rw [dif_neg ea,dif_neg eb]
      exact hf _ _ (fun e => hne (Subtype.ext (Subtype.mk.inj e))) hm

/-- It suffices to color the original core if every eligible large block
has a second core on its outside lines with a large intersecting family.
For very large cores the clique size condition is vacuous. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∃ b ∈ K, n ≤ 2 * b.card) →
    (∀ b ∈ K, n ≤ 2 * b.card →
      let u := n - b.card
      let V := (K.erase b).filter (fun e => 2 ≤ (e ∩ (univ \ b)).card)
      let q := if u+2 ≤ b.card then b.card+1 else b.card
      11 ≤ u ∧
      (∃ x ∈ b, 3 ≤ (V.filter (fun e => x ∈ e)).card) ∧
      b.card < (3*u - 5 + 3*((u-2)/2))/2 ∧
      (∀ a ∈ V, (a ∩ (univ \ b)).card + 3 ≤ u) ∧
      ∃ W ⊆ V, W.Nonempty ∧
        (∃ F ⊆ W, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) ∧
          2*q+1 < W.card + F.card ∧ F.card ≤ u + u.sqrt + 1) ∧
        ∀ A ∈ W, q ≤ ((W.erase A).filter (fun B => (A ∩ B).Nonempty)).card) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card) →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2.H3 := by
  intro hp hr
  filter_upwards [hr, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro K hsize hK hbig hall S hSK hsmall hdeg
  by_contra hbad
  apply hbad
  refine hn K hsize hK hbig ?_ S hSK hsmall hdeg
  intro b hb hb2
  obtain ⟨hu,hx,hband,hspan,_⟩ := hall b hb hb2
  refine ⟨hu,hx,hband,hspan,?_⟩
  let U := (univ : Finset (Fin n)) \ b
  let V := (K.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let q := if n-b.card+2 ≤ b.card then b.card+1 else b.card
  have hu' : U.card = n-b.card := by
    dsimp [U]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1 :=
    fun _ ha _ hc hne =>
      OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.inter_card_le_one K hK ha hc hne
  have hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ K, i ∈ e ∧ j ∈ e := by
    intro i j hij
    obtain ⟨e,he,_⟩ := hK i j hij
    exact ⟨e,he⟩
  have hlow : 3 ≤ U.card := by omega
  have hub : U.card ≤ b.card := by omega
  apply obstruction (q := q) V hp
  · intro F hF hc
    have hFK : F ⊆ K := hF.trans ((filter_subset _ _).trans (erase_subset _ _))
    rw [← hu']
    apply clique_bound F U (fun a ha c hc => hlin a (hFK ha) c (hFK hc))
      (fun a ha => (mem_filter.mp (hF ha)).2) _ hc
    intro a ha
    have hab := (mem_erase.mp (mem_filter.mp (hF ha)).1).1
    have hone := hlin a (hFK ha) b hb hab
    have hsum := card_inter_add_card_sdiff a b
    rw [show a ∩ U = a \ b by ext; simp [U]]
    omega
  · intro hcolor
    apply hbad
    apply E19LargeNR1.color_core_of_full hn1 hSK
    by_cases h : n-b.card+2 ≤ b.card
    · have heq : q = b.card+1 := if_pos h
      exact E19LargeNR1.color_of_k_le_b_add_one K b hb hsize hlin hcov hcolor heq.le hlow hub
        (E19LargeNR1.quad_of_u7_b_ge_u_add2 (by change 7 ≤ U.card; omega) (by change U.card+2 ≤ b.card; omega))
    · have heq : q = b.card := if_neg h
      exact E19LargeNR1.color_of_k_le_b K b hb hsize hlin hcov hcolor heq.le
        (le_trans (by decide : 1 ≤ 3) hlow) hub

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2_H3_R1
