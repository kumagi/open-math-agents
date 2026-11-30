import Certificates
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # A local one-four-cycle construction by adding one vertex -/

namespace Erdos60TripleExtension

open SimpleGraph
open Erdos60Catalogue (cross shapes)

section GraphConstruction

variable {α : Type*}

/-- A new vertex adjacent precisely to `S`, with the old graph preserved. -/
def attach [DecidableEq α] (G : SimpleGraph α) (S : Finset α) : SimpleGraph (Option α) where
  Adj
    | some a, some b => G.Adj a b
    | none, some b => b ∈ S
    | some a, none => a ∈ S
    | none, none => False
  symm.symm a b := by
    cases a <;> cases b
    · exact id
    · exact id
    · exact id
    · exact SimpleGraph.Adj.symm
  loopless.irrefl a := by
    cases a
    · exact id
    · exact G.irrefl

@[simp] theorem attach_some_some [DecidableEq α] (G : SimpleGraph α) (S : Finset α) (a b : α) :
    (attach G S).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem attach_none_some [DecidableEq α] (G : SimpleGraph α) (S : Finset α) (a : α) :
    (attach G S).Adj none (some a) ↔ a ∈ S := Iff.rfl

@[simp] theorem attach_some_none [DecidableEq α] (G : SimpleGraph α) (S : Finset α) (a : α) :
    (attach G S).Adj (some a) none ↔ a ∈ S := Iff.rfl

instance [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    DecidableRel (attach G S).Adj
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))
  | none, some b => inferInstanceAs (Decidable (b ∈ S))
  | some a, none => inferInstanceAs (Decidable (a ∈ S))
  | none, none => inferInstanceAs (Decidable False)

def copyOfFour (G : SimpleGraph α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) :
    Copy (cycleGraph 4) G := by
  let p : Fin 4 → α := ![a, c, b, d]
  refine ⟨⟨p, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simpa [p] using hac
      | simpa [p] using hac.symm
      | simpa [p] using had
      | simpa [p] using had.symm
      | simpa [p] using hbc
      | simpa [p] using hbc.symm
      | simpa [p] using hbd
      | simpa [p] using hbd.symm
  · intro i j hp
    have h₁ := hac.ne
    have h₂ := had.ne
    have h₃ := hbc.ne
    have h₄ := hbd.ne
    fin_cases i <;> fin_cases j <;> simp [p] at hp ⊢ <;> grind

theorem common_unique {G : SimpleGraph α} (hf : (cycleGraph 4).Free G)
    {a b c d : α} (hab : a ≠ b)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) :
    c = d := by
  by_contra hcd
  exact hf ⟨copyOfFour G hab hcd hac had hbc hbd⟩

end GraphConstruction

section Uniqueness

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {v z w : α}

/-- Any vertex adjacent to two of the three attachment vertices is the center of the wedge. -/
theorem around (hf : (cycleGraph 4).Free G) (hvz : G.Adj v z) (hvw : G.Adj v w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t))
    {k a b : α} (ha : a ∈ ({v, z, w} : Finset α)) (hb : b ∈ ({v, z, w} : Finset α))
    (hab : a ≠ b) (hka : G.Adj k a) (hkb : G.Adj k b) :
    k = v ∧ ({a, b} : Finset α) = {z, w} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact (hvz' k ⟨hka.symm, hkb.symm⟩).elim
  · exact (hvw' k ⟨hka.symm, hkb.symm⟩).elim
  · exact (hvz' k ⟨hkb.symm, hka.symm⟩).elim
  · exact (hab rfl).elim
  · exact ⟨common_unique hf hab hka.symm hvz.symm hkb.symm hvw.symm, rfl⟩
  · exact (hvw' k ⟨hkb.symm, hka.symm⟩).elim
  · exact ⟨common_unique hf hab hka.symm hvw.symm hkb.symm hvz.symm, Finset.pair_comm _ _⟩
  · exact (hab rfl).elim

theorem pair_some {a b z w : α} (h : ({a, b} : Finset α) = {z, w}) :
    ({some a, some b} : Finset (Option α)) = {some z, some w} := by
  simpa using congrArg (Finset.map Function.Embedding.some) h

theorem attachment_diagonals (hf : (cycleGraph 4).Free G) (hvz : G.Adj v z) (hvw : G.Adj v w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t)) :
    let H := attach G {v, z, w}
    ∀ a b c d, a ≠ b → c ≠ d →
      H.Adj a c → H.Adj a d → H.Adj b c → H.Adj b d →
      (({a, b} : Finset _) = {none, some v} ∧ ({c, d} : Finset _) = {some z, some w}) ∨
      (({a, b} : Finset _) = {some z, some w} ∧ ({c, d} : Finset _) = {none, some v}) := by
  dsimp only
  intro a b c d hab hcd hac had hbc hbd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [attach_some_some, attach_some_none, attach_none_some, ne_eq, Option.some.injEq, not_true_eq_false] at *
  all_goals first | exact (hab rfl).elim | exact (hcd rfl).elim |
    exact (SimpleGraph.irrefl _ hac).elim | exact (SimpleGraph.irrefl _ had).elim |
    exact (SimpleGraph.irrefl _ hbc).elim | exact (SimpleGraph.irrefl _ hbd).elim | skip
  case none.some.some.some b c d =>
    obtain ⟨rfl, h⟩ := around hf hvz hvw hvz' hvw' hac had hcd hbc hbd
    exact Or.inl ⟨rfl, pair_some h⟩
  case some.none.some.some a c d =>
    obtain ⟨rfl, h⟩ := around hf hvz hvw hvz' hvw' hbc hbd hcd hac had
    exact Or.inl ⟨Finset.pair_comm _ _, pair_some h⟩
  case some.some.none.some a b d =>
    obtain ⟨rfl, h⟩ := around hf hvz hvw hvz' hvw' hac hbc hab had.symm hbd.symm
    exact Or.inr ⟨pair_some h, rfl⟩
  case some.some.some.none a b c =>
    obtain ⟨rfl, h⟩ := around hf hvz hvw hvz' hvw' had hbd hab hac.symm hbc.symm
    exact Or.inr ⟨pair_some h, Finset.pair_comm _ _⟩
  case some.some.some.some a b c d =>
    exact (hcd (common_unique hf hab hac had hbc hbd)).elim

theorem attachment_shape (hf : (cycleGraph 4).Free G) (hvz : G.Adj v z) (hvw : G.Adj v w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t))
    {S : (attach G {v, z, w}).Subgraph} (e : cycleGraph 4 ≃g S.coe) :
    S.verts = ↑(({none, some v} : Finset (Option α)) ∪ {some z, some w}) ∧
      ∀ x y, S.Adj x y ↔ cross {none, some v} {some z, some w} x y := by
  let p : Fin 4 → Option α := fun i => (e i).val
  have inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have ha : p 0 ≠ p 2 := fun h => absurd (inj h) (by decide)
  have hb : p 1 ≠ p 3 := fun h => absurd (inj h) (by decide)
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
      (attach G {v, z, w}).Adj (p i) (p j) :=
    S.adj_sub (e.map_adj_iff.mpr h)
  obtain ⟨hverts, hadj⟩ := shapes S e
  change S.verts = ↑(({p 0, p 2} : Finset (Option α)) ∪ {p 1, p 3}) at hverts
  change ∀ x y, S.Adj x y ↔ cross {p 0, p 2} {p 1, p 3} x y at hadj
  rcases attachment_diagonals hf hvz hvw hvz' hvw' (p 0) (p 2) (p 1) (p 3) ha hb
      (edge 0 1 (by decide)) (edge 0 3 (by decide)) (edge 2 1 (by decide))
      (edge 2 3 (by decide)) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨by simpa [hl, hr] using hverts, fun x y => by simpa [hl, hr] using hadj x y⟩
  · exact ⟨by simpa [hl, hr, Finset.union_comm] using hverts,
      fun x y => by simpa [hl, hr, cross, or_comm] using hadj x y⟩

/-- Attaching a new vertex to a wedge formed by two triangle-free edges creates exactly one four-cycle. -/
theorem attachment_one_copy [Fintype α] (hf : (cycleGraph 4).Free G)
    (hvz : G.Adj v z) (hvw : G.Adj v w) (hzw : z ≠ w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t)) :
    let H := attach G {v, z, w}
    {S : H.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  let H := attach G {v, z, w}
  have upper : {S : H.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro S ⟨e⟩ T ⟨f⟩
    obtain ⟨vs, es⟩ := attachment_shape hf hvz hvw hvz' hvw' e.symm
    obtain ⟨vt, et⟩ := attachment_shape hf hvz hvw hvz' hvw' f.symm
    exact Subgraph.ext (vs.trans vt.symm) (funext fun x => funext fun y =>
      propext ((es x y).trans (et x y).symm))
  have copy : Copy (cycleGraph 4) H :=
    copyOfFour H (a := none) (b := some v) (c := some z) (d := some w)
      (by simp) (by simpa) (by simp [H]) (by simp [H]) hvz hvw
  have present : {S : H.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.Nonempty :=
    ⟨copy.toSubgraph, ⟨copy.isoToSubgraph.symm⟩⟩
  have lower := present.ncard_pos
  change {S : H.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1
  omega

/-- Attaching to the first edge of the wedge alone preserves four-cycle-freeness. -/
theorem attachment_two_free (hf : (cycleGraph 4).Free G)
    (hvz : G.Adj v z) (hvw : G.Adj v w) (hzw : z ≠ w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t)) :
    (cycleGraph 4).Free (attach G {v, z}) := by
  let H := attach G {v, z}
  let J := attach G {v, z, w}
  have hsub : H ≤ J := by
    intro a b h
    cases a <;> cases b <;> simp [H, J, attach] at h ⊢
    all_goals tauto
  rintro ⟨c⟩
  let bigger := (Copy.ofLE H J hsub).comp c
  have e : bigger.toSubgraph.Adj none (some w) := by
    apply (attachment_shape hf hvz hvw hvz' hvw' bigger.isoToSubgraph).2 _ _ |>.mpr
    simp [cross]
  obtain ⟨i, j, hij, hi, hj⟩ :
      ∃ i j, (cycleGraph 4).Adj i j ∧ bigger i = none ∧ bigger j = some w := by
    simpa [Copy.toSubgraph, Subgraph.map_adj, Relation.Map] using e
  have huv : H.Adj (c i) (c j) := c.toHom.map_adj hij
  change c i = none at hi
  change c j = some w at hj
  rw [hi, hj] at huv
  change w ∈ ({v, z} : Finset α) at huv
  simp [hvw.ne.symm, hzw.symm] at huv

end Uniqueness

/-- Attaching a new vertex increases the edge count by its degree. -/
theorem attachment_edges {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    (attach G S).edgeFinset.card = G.edgeFinset.card + S.card := by
  let H := attach G S
  have hdelete : H.deleteIncidenceSet none = G.map Function.Embedding.some := by
    ext a b
    rw [deleteIncidenceSet_adj, SimpleGraph.map_adj]
    cases a <;> cases b <;> simp [H, attach, Function.Embedding.some]
  have hnei : H.neighborFinset none = S.map Function.Embedding.some := by
    ext a
    rw [mem_neighborFinset]
    cases a <;> simp [H, attach, Function.Embedding.some]
  have hdeg := congrArg Finset.card hnei
  rw [card_neighborFinset_eq_degree, Finset.card_map] at hdeg
  have hdeleteCard : (H.deleteIncidenceSet none).edgeFinset.card = G.edgeFinset.card := by
    calc
      _ = (H.deleteIncidenceSet none).edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
      _ = (G.map Function.Embedding.some).edgeSet.ncard := by rw [hdelete]
      _ = _ := by
        rw [Set.ncard_eq_toFinset_card']
        exact card_edgeFinset_map Function.Embedding.some G
  have hcard := H.card_edgeFinset_deleteIncidenceSet none
  rw [hdeleteCard, hdeg] at hcard
  have hle := H.degree_le_card_edgeFinset (v := none)
  rw [hdeg] at hle
  change H.edgeFinset.card = G.edgeFinset.card + S.card
  omega

/-- A graph isomorphism restricts to an isomorphism of every subgraph onto its image. -/
def isoOfSubgraphMap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (S : G.Subgraph) : S.coe ≃g (S.map e.toHom).coe where
  __ := Equiv.image e.toEquiv S.verts
  map_rel_iff' := by
    intro x y
    change (S.map e.toHom).Adj (e x.val) (e y.val) ↔ S.Adj x.val y.val
    simp [Subgraph.map_adj, Relation.Map, e.injective.eq_iff]

theorem cycle_count_congr {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) :
    {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard =
      {S : H.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard := by
  have left (S : G.Subgraph) : (S.map e.toHom).map e.symm.toHom = S := by
    rw [← Subgraph.map_comp, SimpleGraph.Iso.symm_toHom_comp_toHom, Subgraph.map_id]
  have right (T : H.Subgraph) : (T.map e.symm.toHom).map e.toHom = T := by
    rw [← Subgraph.map_comp, SimpleGraph.Iso.toHom_comp_symm_toHom, Subgraph.map_id]
  apply Set.ncard_congr (fun S _ => S.map e.toHom)
  · rintro S ⟨f⟩
    exact ⟨(isoOfSubgraphMap e S).symm.trans f⟩
  · intro S T _ _ h
    rw [← left S, ← left T, h]
  · rintro T ⟨f⟩
    exact ⟨T.map e.symm.toHom, ⟨(isoOfSubgraphMap e.symm T).symm.trans f⟩, right T⟩

/-- The construction gives a one-copy example above extremality whenever the edge gap is at most two. -/
theorem one_copy_above_extremal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v z w : Fin n} (hf : (cycleGraph 4).Free G)
    (hvz : G.Adj v z) (hvw : G.Adj v w) (hzw : z ≠ w)
    (hvz' : ∀ t, ¬ (G.Adj v t ∧ G.Adj z t))
    (hvw' : ∀ t, ¬ (G.Adj v t ∧ G.Adj w t))
    (hgap : extremalNumber (n + 1) (cycleGraph 4) < G.edgeFinset.card + 3) :
    ∃ (K : SimpleGraph (Fin (n + 1))) (d : DecidableRel K.Adj),
      extremalNumber (n + 1) (cycleGraph 4) < (letI := d; K.edgeFinset.card) ∧
      {S : K.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  let H := attach G {v, z, w}
  let K := H.comap (finSuccEquiv n)
  let e : K ≃g H := Iso.comap (finSuccEquiv n) H
  have hthree : ({v, z, w} : Finset (Fin n)).card = 3 := by
    have hn : v ∉ ({z, w} : Finset (Fin n)) := by
      simp [hvz.ne, hvw.ne]
    rw [Finset.card_insert_of_notMem hn, Finset.card_pair hzw]
  refine ⟨K, inferInstance, ?_, ?_⟩
  · change extremalNumber (n + 1) (cycleGraph 4) < K.edgeFinset.card
    rw [e.card_edgeFinset_eq, attachment_edges, hthree]
    exact hgap
  · rw [cycle_count_congr e]
    exact attachment_one_copy hf hvz hvw hzw hvz' hvw'

/-- Unbounded orders meeting the local wedge and extremal gap hypotheses refute the eventual bound. -/
theorem eventual_two_copies_fails
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
      (cycleGraph 4).Free G ∧
      extremalNumber (n + 1) (cycleGraph 4) < (letI := d; G.edgeFinset.card + 3) ∧
      ∃ v z w, G.Adj v z ∧ G.Adj v w ∧ z ≠ w ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj z t)) ∧ (∀ t, ¬ (G.Adj v t ∧ G.Adj w t))) :
    ¬(type_of% @Erdos60.erdos_60.variants.two_copies) := by
  intro eventual
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventual
  obtain ⟨n, hn, G, d, hf, hgap, v, z, w, hvz, hvw, hzw, hvz', hvw'⟩ := h N
  let _ := d
  obtain ⟨K, dk, hK, hc⟩ := one_copy_above_extremal G hf hvz hvw hzw hvz' hvw' hgap
  let _ := dk
  have hbad := hN (n + 1) (by omega) K hK
  rw [hc] at hbad
  omega

end Erdos60TripleExtension

#print axioms Erdos60TripleExtension.attachment_one_copy
#print axioms Erdos60TripleExtension.attachment_edges
#print axioms Erdos60TripleExtension.one_copy_above_extremal
#print axioms Erdos60TripleExtension.eventual_two_copies_fails
