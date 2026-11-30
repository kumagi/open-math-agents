import TripleExtension
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Subspace

/-! # Orthogonal polarity graphs for the one-copy construction -/

noncomputable section

namespace Erdos60Polarity

open SimpleGraph Module Projectivization
open scoped LinearAlgebra.Projectivization

abbrev Plane (K : Type*) := Fin 3 → K

variable {K : Type*} [Field K]

def form (K : Type*) [Field K] : LinearMap.BilinForm K (Plane K) :=
  LinearMap.mk₂ K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 2)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)

@[simp] theorem form_apply (x y : Plane K) :
    form K x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 2 := rfl

theorem form_symm : (form K).IsSymm := by
  constructor
  intro x y
  simp
  ring

theorem form_nondegenerate : (form K).Nondegenerate := by
  constructor
  · intro x hx
    have h0 : x 0 = 0 := by simpa using hx ![0, 1, 0]
    have h1 : x 1 = 0 := by simpa using hx ![1, 0, 0]
    have h2 : x 2 = 0 := by simpa using hx ![0, 0, 1]
    funext i
    fin_cases i <;> assumption
  · intro x hx
    have hx' (y : Plane K) : form K x y = 0 := by rw [form_symm.eq, hx]
    have h0 : x 0 = 0 := by simpa using hx' ![0, 1, 0]
    have h1 : x 1 = 0 := by simpa using hx' ![1, 0, 0]
    have h2 : x 2 = 0 := by simpa using hx' ![0, 0, 1]
    funext i
    fin_cases i <;> assumption

def graph : SimpleGraph (ℙ K (Plane K)) where
  Adj p q := p ≠ q ∧ form K p.rep q.rep = 0
  symm.symm p q h := ⟨h.1.symm, (form_symm.eq p.rep q.rep).symm ▸ h.2⟩
  loopless.irrefl _ h := h.1 rfl

theorem rank_join {p q : ℙ K (Plane K)} (hpq : p ≠ q) :
    finrank K (p.submodule ⊔ q.submodule : Submodule K (Plane K)) = 2 := by
  have le_p := Submodule.finrank_mono (inf_le_left :
    p.submodule ⊓ q.submodule ≤ p.submodule)
  have le_q := Submodule.finrank_mono (inf_le_right :
    p.submodule ⊓ q.submodule ≤ q.submodule)
  have sum := p.submodule.finrank_sup_add_finrank_inf_eq q.submodule
  rw [p.finrank_submodule] at le_p
  rw [q.finrank_submodule] at le_q
  rw [p.finrank_submodule, q.finrank_submodule] at sum
  by_contra h
  have hrank : finrank K (p.submodule ⊓ q.submodule : Submodule K (Plane K)) = 1 := by omega
  have ep : p.submodule ⊓ q.submodule = p.submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (hrank.trans p.finrank_submodule.symm)
  have eq : p.submodule ⊓ q.submodule = q.submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (hrank.trans q.finrank_submodule.symm)
  exact hpq (submodule_injective (ep.symm.trans eq))

theorem orthogonal_rep {p : ℙ K (Plane K)} {v : Plane K} :
    v ∈ (form K).orthogonal p.submodule ↔ form K p.rep v = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff, p.submodule_eq]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  · intro h u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [LinearMap.map_smul, LinearMap.smul_apply, h, smul_zero]

theorem orthogonal_join {p q : ℙ K (Plane K)} {v : Plane K}
    (hp : form K p.rep v = 0) (hq : form K q.rep v = 0) :
    v ∈ (form K).orthogonal (p.submodule ⊔ q.submodule) := by
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  have hpa := LinearMap.BilinForm.mem_orthogonal_iff.mp (orthogonal_rep.mpr hp) a ha
  have hqb := LinearMap.BilinForm.mem_orthogonal_iff.mp (orthogonal_rep.mpr hq) b hb
  simp only [LinearMap.map_add, LinearMap.add_apply, hpa, hqb, add_zero]

theorem common_neighbor_unique {p q r s : ℙ K (Plane K)} (hpq : p ≠ q)
    (hpr : graph.Adj p r) (hps : graph.Adj p s)
    (hqr : graph.Adj q r) (hqs : graph.Adj q s) : r = s := by
  let W := (form K).orthogonal (p.submodule ⊔ q.submodule)
  have hrank : finrank K W = 1 := by
    rw [show W = (form K).orthogonal (p.submodule ⊔ q.submodule) from rfl,
      LinearMap.BilinForm.finrank_orthogonal form_nondegenerate, rank_join hpq]
    simp [Plane]
  have hsub (t : ℙ K (Plane K)) (ht : t.rep ∈ W) : t.submodule = W := by
    have hle : t.submodule ≤ W := by
      rw [t.submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact ht
    exact Submodule.eq_of_le_of_finrank_eq hle (t.finrank_submodule.trans hrank.symm)
  exact submodule_injective
    ((hsub r (orthogonal_join hpr.2 hqr.2)).trans (hsub s (orthogonal_join hps.2 hqs.2)).symm)

theorem graph_free : (cycleGraph 4).Free (graph (K := K)) := by
  rintro ⟨c⟩
  have h := common_neighbor_unique
    (c.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (c.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    (c.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
    (c.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
    (c.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
  exact (by decide : (1 : Fin 4) ≠ 3) (c.injective h)

theorem form_mk_left_zero (x y : Plane K) (hx : x ≠ 0) :
    form K (mk K x hx).rep y = 0 ↔ form K x y = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  rw [← ha]
  simp [LinearMap.smul_apply, Units.smul_def]

theorem form_mk_right_zero (x y : Plane K) (hy : y ≠ 0) :
    form K x (mk K y hy).rep = 0 ↔ form K x y = 0 := by
  rw [form_symm.eq x, form_symm.eq x, form_mk_left_zero]

/-- Two triangle-free edges in the polarity graph meet at the point of `(1,0,0)`. -/
theorem wedge : ∃ v z w : ℙ K (Plane K), graph.Adj v z ∧ graph.Adj v w ∧ z ≠ w ∧
    (∀ t, ¬ (graph.Adj v t ∧ graph.Adj z t)) ∧
    (∀ t, ¬ (graph.Adj v t ∧ graph.Adj w t)) := by
  let a : Plane K := ![1, 0, 0]
  let b : Plane K := ![0, 0, 1]
  let c : Plane K := ![1, 0, 1]
  have ha : a ≠ 0 := by intro h; simpa [a] using congrFun h (0 : Fin 3)
  have hb : b ≠ 0 := by intro h; simpa [b] using congrFun h (2 : Fin 3)
  have hc : c ≠ 0 := by intro h; simpa [c] using congrFun h (0 : Fin 3)
  let v := mk K a ha
  let z := mk K b hb
  let w := mk K c hc
  have hvz : v ≠ z := by
    rintro h
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' K a b ha hb).mp h
    simpa [a, b] using congrFun ht (0 : Fin 3)
  have hvw : v ≠ w := by
    rintro h
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' K a c ha hc).mp h
    have ht0 : t = 0 := by simpa [a, c] using congrFun ht (2 : Fin 3)
    simpa [a, c, ht0] using congrFun ht (0 : Fin 3)
  have hzw : z ≠ w := by
    rintro h
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' K b c hb hc).mp h
    have ht0 : t = 0 := by simpa [b, c] using congrFun ht (0 : Fin 3)
    simpa [b, c, ht0] using congrFun ht (2 : Fin 3)
  have h0 (t : ℙ K (Plane K)) (h : graph.Adj v t) (ht : t.rep 2 = 0) : False := by
    have h1 : t.rep 1 = 0 := by
      simpa [a] using (form_mk_left_zero a t.rep ha).mp h.2
    apply h.1
    symm
    change t = mk K a ha
    rw [← t.mk_rep, mk_eq_mk_iff']
    refine ⟨t.rep 0, funext ?_⟩
    intro i
    fin_cases i <;> simp [a, h1, ht]
  refine ⟨v, z, w, ⟨hvz, ?_⟩, ⟨hvw, ?_⟩, hzw, ?_, ?_⟩
  · change form K (mk K a ha).rep (mk K b hb).rep = 0
    rw [form_mk_left_zero, form_mk_right_zero]
    simp [a, b]
  · change form K (mk K a ha).rep (mk K c hc).rep = 0
    rw [form_mk_left_zero, form_mk_right_zero]
    simp [a, c]
  · rintro t ⟨htv, htz⟩
    apply h0 t htv
    simpa [b] using (form_mk_left_zero b t.rep hb).mp htz.2
  · rintro t ⟨htv, htw⟩
    apply h0 t htv
    have h1 : t.rep 1 = 0 := by
      simpa [a] using (form_mk_left_zero a t.rep ha).mp htv.2
    simpa [c, h1] using (form_mk_left_zero c t.rep hc).mp htw.2

/-- A projective subspace has the same points as the projectivization of its vector subspace. -/
def subspaceEquiv (S : Submodule K (Plane K)) :
    ℙ K S ≃ {p : ℙ K (Plane K) // p ∈ S.projectivization} := by
  have inj : Function.Injective S.subtype := Subtype.val_injective
  let f := Projectivization.map S.subtype inj
  have hf (p : ℙ K S) : f p ∈ S.projectivization := by
    induction p using Projectivization.ind with
    | h v hv =>
      dsimp only [f]
      rw [map_mk, Submodule.mk_mem_projectivization_iff]
      exact v.property
  refine Equiv.ofBijective (fun p => ⟨f p, hf p⟩) ⟨?_, ?_⟩
  · intro p q h
    exact (Projectivization.map_injective (τ := RingHom.id K) S.subtype inj)
      (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    have hv : p.rep ∈ S := by
      rwa [← p.mk_rep, Submodule.mk_mem_projectivization_iff] at hp
    let v : S := ⟨p.rep, hv⟩
    have hn : v ≠ 0 := fun h => p.rep_nonzero (congrArg Subtype.val h)
    refine ⟨mk K v hn, Subtype.ext ?_⟩
    change f (mk K v hn) = p
    dsimp only [f]
    rw [map_mk]
    exact p.mk_rep

theorem subspace_card [Finite K] (S : Submodule K (Plane K))
    (h : finrank K S = 2) :
    {p : ℙ K (Plane K) | p ∈ S.projectivization}.ncard = Nat.card K + 1 := by
  calc
    _ = Nat.card {p : ℙ K (Plane K) // p ∈ S.projectivization} :=
      (Nat.card_coe_set_eq _).symm
    _ = Nat.card (ℙ K S) := (Nat.card_congr (subspaceEquiv S)).symm
    _ = _ := Projectivization.card_of_finrank_two K S h

theorem vertex_count [Finite K] :
    Nat.card (ℙ K (Plane K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  have h : finrank K (Plane K) = 3 := by simp [Plane]
  rw [Projectivization.card_of_finrank K _ h]
  simp [Finset.sum_range_succ]
  omega

theorem mem_projective_orthogonal (p t : ℙ K (Plane K)) :
    t ∈ ((form K).orthogonal p.submodule).projectivization ↔
      form K p.rep t.rep = 0 := by
  conv_lhs => rw [← t.mk_rep]
  rw [Submodule.mk_mem_projectivization_iff, orthogonal_rep]

theorem line_count [Finite K] (p : ℙ K (Plane K)) :
    {t : ℙ K (Plane K) | form K p.rep t.rep = 0}.ncard = Nat.card K + 1 := by
  have eq : {t : ℙ K (Plane K) | form K p.rep t.rep = 0} =
      {t : ℙ K (Plane K) | t ∈ ((form K).orthogonal p.submodule).projectivization} := by
    ext t
    exact (mem_projective_orthogonal p t).symm
  rw [eq]
  apply subspace_card
  rw [LinearMap.BilinForm.finrank_orthogonal form_nondegenerate, p.finrank_submodule]
  simp [Plane]

theorem form_self_zero_iff [CharP K 2] (x : Plane K) :
    form K x x = 0 ↔ x 2 = 0 := by
  have h2 : (2 : K) = 0 := (CharP.cast_eq_zero_iff K 2 2).mpr (dvd_refl 2)
  rw [form_apply, mul_comm (x 1) (x 0), ← two_mul, h2, zero_mul, zero_add, mul_eq_zero]
  simp

theorem absolute_count [Finite K] [CharP K 2] :
    {p : ℙ K (Plane K) | form K p.rep p.rep = 0}.ncard = Nat.card K + 1 := by
  let projection : Plane K →ₗ[K] K := LinearMap.proj (2 : Fin 3)
  have hsurj : Function.Surjective projection :=
    fun a => ⟨![0, 0, a], by simp [projection]⟩
  have hrank := projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self] at hrank
  have hdim : finrank K (Plane K) = 3 := by simp [Plane]
  have eq : {p : ℙ K (Plane K) | form K p.rep p.rep = 0} =
      {p : ℙ K (Plane K) | p ∈ projection.ker.projectivization} := by
    ext p
    change form K p.rep p.rep = 0 ↔ p ∈ projection.ker.projectivization
    conv_rhs => rw [← p.mk_rep]
    rw [Submodule.mk_mem_projectivization_iff, form_self_zero_iff, LinearMap.mem_ker]
    rfl
  rw [eq]
  exact subspace_card _ (by omega)

theorem degree_plus_indicator [Finite K] (p : ℙ K (Plane K)) :
    let _ : Fintype (ℙ K (Plane K)) := Fintype.ofFinite _
    let _ : DecidableRel (graph (K := K)).Adj := Classical.decRel _
    let _ : Decidable (form K p.rep p.rep = 0) := Classical.propDecidable _
    graph.degree p + (if form K p.rep p.rep = 0 then 1 else 0) = Nat.card K + 1 := by
  classical
  dsimp only
  let _ : Fintype (ℙ K (Plane K)) := Fintype.ofFinite _
  let _ : DecidableRel (graph (K := K)).Adj := Classical.decRel _
  let L : Set (ℙ K (Plane K)) := {t | form K p.rep t.rep = 0}
  have eq : graph.neighborSet p = L \ {p} := by
    ext t
    change (p ≠ t ∧ form K p.rep t.rep = 0) ↔
      form K p.rep t.rep = 0 ∧ t ≠ p
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  change (graph.neighborSet p).toFinset.card +
    (if form K p.rep p.rep = 0 then 1 else 0) = _
  rw [← Set.ncard_eq_toFinset_card', eq, ← line_count p]
  change (L \ {p}).ncard + (if p ∈ L then 1 else 0) = L.ncard
  by_cases hp : p ∈ L
  · rw [if_pos hp, Set.ncard_sdiff_singleton_add_one hp]
  · have dif : L \ {p} = L := Set.sdiff_singleton_eq_self hp
    simp [hp, dif]

theorem edge_count [Finite K] [CharP K 2] :
    (graph (K := K)).edgeSet.ncard = Nat.card K * (Nat.card K + 1) ^ 2 / 2 := by
  classical
  let _ : Fintype (ℙ K (Plane K)) := Fintype.ofFinite _
  let G := graph (K := K)
  let q := Nat.card K
  have hvertices : Fintype.card (ℙ K (Plane K)) = q ^ 2 + q + 1 := by
    rw [Fintype.card_eq_nat_card, vertex_count]
  have hindicator : (∑ p : ℙ K (Plane K), if form K p.rep p.rep = 0 then 1 else 0)
      = q + 1 := by
    let points : Set (ℙ K (Plane K)) := {p | form K p.rep p.rep = 0}
    have eq : points.toFinset =
        Finset.univ.filter (fun p => form K p.rep p.rep = 0) := by
      ext p
      simp only [Set.mem_toFinset, Finset.mem_filter_univ, points, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl),
      mul_one, ← eq, ← Set.ncard_eq_toFinset_card']
    exact absolute_count (K := K)
  have hsum : (∑ p, G.degree p) + (∑ p : ℙ K (Plane K),
      if form K p.rep p.rep = 0 then 1 else 0) = (q ^ 2 + q + 1) * (q + 1) := by
    rw [← Finset.sum_add_distrib]
    have h (p : ℙ K (Plane K)) : G.degree p +
        (if form K p.rep p.rep = 0 then 1 else 0) = q + 1 :=
      degree_plus_indicator p
    simp_rw [h]
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, hvertices]
  rw [G.sum_degrees_eq_twice_card_edges, hindicator] at hsum
  have hpoly : (q ^ 2 + q + 1) * (q + 1) = q * (q + 1)^2 + (q + 1) := by ring
  rw [hpoly] at hsum
  change G.edgeSet.ncard = q * (q + 1)^2 / 2
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card = _
  omega

/-- A base polarity graph, recorded with only the properties required by the extension. -/
def HasPolarityBase (q : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin (q ^ 2 + q + 1))) (d : DecidableRel G.Adj),
    (cycleGraph 4).Free G ∧
    (letI := d; G.edgeFinset.card) = q * (q + 1)^2 / 2 ∧
    ∃ v z w, G.Adj v z ∧ G.Adj v w ∧ z ≠ w ∧
      (∀ t, ¬ (G.Adj v t ∧ G.Adj z t)) ∧
      (∀ t, ¬ (G.Adj v t ∧ G.Adj w t))

theorem finite_base (K : Type*) [Field K] [Finite K] [CharP K 2] :
    HasPolarityBase (Nat.card K) := by
  classical
  let _ : Fintype (ℙ K (Plane K)) := Fintype.ofFinite _
  let q := Nat.card K
  let n := q ^ 2 + q + 1
  have hcard : Fintype.card (ℙ K (Plane K)) = n := by
    exact Fintype.card_eq_nat_card.trans vertex_count
  let equivalence : Fin n ≃ ℙ K (Plane K) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let G := graph.comap equivalence
  let iso : G ≃g graph := Iso.comap equivalence graph
  refine ⟨G, Classical.decRel _, (free_congr_right iso).mpr graph_free, ?_, ?_⟩
  · change G.edgeFinset.card = q * (q + 1)^2 / 2
    rw [iso.card_edgeFinset_eq]
    exact (Set.ncard_eq_toFinset_card' graph.edgeSet).symm.trans edge_count
  · obtain ⟨v, z, w, hvz, hvw, hzw, hz, hw⟩ := wedge (K := K)
    refine ⟨equivalence.symm v, equivalence.symm z, equivalence.symm w,
      ?_, ?_, equivalence.symm.injective.ne hzw, ?_, ?_⟩
    · simpa [G] using hvz
    · simpa [G] using hvw
    · simpa [G] using fun t => hz (equivalence t)
    · simpa [G] using fun t => hw (equivalence t)

theorem power_two_base (k : ℕ) (hk : k ≠ 0) : HasPolarityBase (2 ^ k) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have base : HasPolarityBase (Nat.card (GaloisField 2 k)) := finite_base (GaloisField 2 k)
  rw [GaloisField.card 2 k hk] at base
  exact base

private theorem lt_power_two (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

theorem lower_bound_of_base {q : ℕ} (base : HasPolarityBase q) :
    q * (q + 1)^2 / 2 + 2 ≤ extremalNumber (q ^ 2 + q + 2) (cycleGraph 4) := by
  classical
  obtain ⟨G, d, hf, hcard, v, z, w, hvz, hvw, hzw, hz, hw⟩ := base
  let _ := d
  let H := Erdos60TripleExtension.attach G {v, z}
  let equiv := finSuccEquiv (q ^ 2 + q + 1)
  let J := H.comap equiv
  let iso : J ≃g H := Iso.comap equiv H
  have hH : (cycleGraph 4).Free H :=
    Erdos60TripleExtension.attachment_two_free hf hvz hvw hzw hz hw
  have hJ := (free_congr_right iso).mpr hH
  have hbound := card_edgeFinset_le_extremalNumber hJ
  rw [iso.card_edgeFinset_eq, Erdos60TripleExtension.attachment_edges, Finset.card_pair hvz.ne,
    hcard] at hbound
  simpa only [Fintype.card_fin] using hbound

/-- At characteristic-two projective orders plus one, the conjectured extremal value is a lower bound. -/
theorem lower_bound (k : ℕ) (hk : k ≠ 0) :
    let q := 2 ^ k
    q * (q + 1)^2 / 2 + 2 ≤ extremalNumber (q ^ 2 + q + 2) (cycleGraph 4) :=
  lower_bound_of_base (power_two_base k hk)

/-- The extremal upper bound from He–Ma–Yang's v1 Conjecture 10.2 on an unbounded
set of exponents suffices to refute the eventual two-copy conjecture. -/
theorem neg_two_copies_of_cofinal_bound
    (bound : ∀ M : ℕ, ∃ k ≥ M,
      let q := 2 ^ k
      extremalNumber (q ^ 2 + q + 2) (cycleGraph 4) ≤ q * (q + 1)^2 / 2 + 2) :
    ¬(type_of% @Erdos60.erdos_60.variants.two_copies) := by
  apply Erdos60TripleExtension.eventual_two_copies_fails
  intro N
  obtain ⟨k, hk, hex⟩ := bound (N + 1)
  have hk0 : k ≠ 0 := by omega
  obtain ⟨G, d, hf, he, wedgeData⟩ := power_two_base k hk0
  let q : ℕ := 2 ^ k
  have hN : N ≤ q ^ 2 + q + 1 := by
    have h : k < q := lt_power_two k
    omega
  have hgap : extremalNumber (q^2 + q + 2) (cycleGraph 4) <
      (letI := d; G.edgeFinset.card + 3) := by
    rw [he]
    exact Nat.lt_succ_of_le hex
  exact ⟨q ^ 2 + q + 1, hN, G, d, hf, hgap, wedgeData⟩

end Erdos60Polarity

#print axioms Erdos60Polarity.graph_free
#print axioms Erdos60Polarity.wedge
#print axioms Erdos60Polarity.edge_count
#print axioms Erdos60Polarity.neg_two_copies_of_cofinal_bound
#print axioms Erdos60Polarity.lower_bound
