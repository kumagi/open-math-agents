import FormalConjectures.ErdosProblems.«60»

/-! # Four-cycle uniqueness certificates for finite catalogue witnesses -/

namespace Erdos60Catalogue

open SimpleGraph

def commonNeighbors {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph (α)) [DecidableRel G.Adj]
    (a b : α) : Finset (α) :=
  Finset.univ.filter fun z => G.Adj a z ∧ G.Adj b z

def uniqueCertificate {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph (α)) [DecidableRel G.Adj]
    (U V : Finset (α)) : Prop :=
  ∀ a b, a ≠ b →
    (commonNeighbors G a b).card ≤ 1 ∨
    ({a, b} = U ∧ commonNeighbors G a b = V) ∨
    ({a, b} = V ∧ commonNeighbors G a b = U)

def cross {α : Type*} [DecidableEq α] (A B : Finset α) (x y : α) : Prop :=
  (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

theorem cycle_cross (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ cross {0, 2} {1, 3} i j := by
  unfold cross
  decide +revert

theorem shapes {α : Type*} [DecidableEq α] {G : SimpleGraph (α)} (S : G.Subgraph)
    (e : cycleGraph 4 ≃g S.coe) :
    let p : Fin 4 → α := fun i => (e i).val
    let A : Finset (α) := {p 0, p 2}
    let B : Finset (α) := {p 1, p 3}
    S.verts = ↑(A ∪ B) ∧ ∀ x y, S.Adj x y ↔ cross A B x y := by
  dsimp only
  let p : Fin 4 → α := fun i => (e i).val
  have vp (i : Fin 4) : p i ∈ S.verts := (e i).property
  have ip {z : α} (hz : z ∈ S.verts) : p (e.symm ⟨z, hz⟩) = z := by
    simp [p]
  have vo (z : α) : z ∈ S.verts ↔ ∃ i, p i = z := by
    exact ⟨fun hz => ⟨_, ip hz⟩, fun ⟨i, hi⟩ => hi ▸ vp i⟩
  have adj (i j : Fin 4) :
      S.Adj (p i) (p j) ↔ (cycleGraph 4).Adj i j := e.map_adj_iff
  change S.verts = ↑(({p 0, p 2} : Finset (α)) ∪ {p 1, p 3}) ∧
    ∀ x y, S.Adj x y ↔ cross {p 0, p 2} {p 1, p 3} x y
  constructor
  · ext z
    rw [vo]
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := (vo x).mp h.fst_mem
      obtain ⟨j, rfl⟩ := (vo y).mp h.snd_mem
      have hc := (cycle_cross i j).mp ((adj i j).mp h)
      simp only [cross, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      rcases hc with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> simp
    · simp only [cross, Finset.mem_insert, Finset.mem_singleton]
      rintro (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;>
        apply (adj _ _).mpr <;> decide

theorem certified_shape {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph (α)} [DecidableRel G.Adj]
    {U V : Finset (α)} (hU : U.card = 2) (hV : V.card = 2)
    (cert : uniqueCertificate G U V)
    {S : G.Subgraph} (e : cycleGraph 4 ≃g S.coe) :
    S.verts = ↑(U ∪ V) ∧ ∀ x y, S.Adj x y ↔ cross U V x y := by
  let p : Fin 4 → α := fun i => (e i).val
  have inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have ha : p 0 ≠ p 2 := fun h => absurd (inj h) (by decide)
  have hb : p 1 ≠ p 3 := fun h => absurd (inj h) (by decide)
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) : G.Adj (p i) (p j) :=
    S.adj_sub (e.map_adj_iff.mpr h)
  let A : Finset (α) := {p 0, p 2}
  let B : Finset (α) := {p 1, p 3}
  have sb : B ⊆ commonNeighbors G (p 0) (p 2) := by
    intro z hz
    change z ∈ ({p 1, p 3} : Finset (α)) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;>
      simp only [commonNeighbors, Finset.mem_filter_univ]
    · exact ⟨edge 0 1 (by decide), edge 2 1 (by decide)⟩
    · exact ⟨edge 0 3 (by decide), edge 2 3 (by decide)⟩
  have bcard : B.card = 2 := Finset.card_pair hb
  have le := Finset.card_le_card sb
  obtain ⟨hverts, hadj⟩ := shapes S e
  change S.verts = ↑(A ∪ B) at hverts
  change ∀ x y, S.Adj x y ↔ cross A B x y at hadj
  rcases cert (p 0) (p 2) ha with h | ⟨ha, hv⟩ | ⟨ha, hu⟩
  · omega
  · have he : B = V := Finset.eq_of_subset_of_card_le (hv ▸ sb) (by rw [bcard, hV])
    exact ⟨by simpa [show A = U from ha, he] using hverts,
      fun x y => by simpa [show A = U from ha, he] using hadj x y⟩
  · have he : B = U := Finset.eq_of_subset_of_card_le (hu ▸ sb) (by rw [bcard, hU])
    exact ⟨by simpa [show A = V from ha, he, Finset.union_comm V U] using hverts,
      fun x y => by simpa [show A = V from ha, he, cross, or_comm] using hadj x y⟩

theorem at_most_one_copy {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph (α)} [DecidableRel G.Adj]
    {U V : Finset (α)} (hU : U.card = 2) (hV : V.card = 2)
    (cert : uniqueCertificate G U V) :
    {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  rintro S ⟨e⟩ T ⟨f⟩
  obtain ⟨vs, as⟩ := certified_shape hU hV cert e.symm
  obtain ⟨vt, at'⟩ := certified_shape hU hV cert f.symm
  exact Subgraph.ext (vs.trans vt.symm) (funext fun x => funext fun y =>
    propext ((as x y).trans (at' x y).symm))

theorem exactly_one_copy {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph (α)} [DecidableRel G.Adj]
    {U V : Finset (α)} (hU : U.card = 2) (hV : V.card = 2)
    (cert : uniqueCertificate G U V) (c : Copy (cycleGraph 4) G) :
    {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  have upper := at_most_one_copy hU hV cert
  have present : {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.Nonempty :=
    ⟨c.toSubgraph, ⟨c.isoToSubgraph.symm⟩⟩
  have lower := present.ncard_pos
  omega

/-- Read a simple graph from symmetric pairs of bits in its row masks. -/
def fromRows {n : ℕ} (row : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (row a).testBit b = true ∧ (row b).testBit a = true
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

instance {n : ℕ} (row : Fin n → ℕ) : DecidableRel (fromRows row).Adj :=
  fun a b => inferInstanceAs
    (Decidable (a ≠ b ∧ (row a).testBit b = true ∧ (row b).testBit a = true))

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def witness24 : SimpleGraph (Fin 24) :=
  fromRows ![4227102, 526373, 25091, 8388945, 263305, 2099394,
    82216, 132656, 1053256, 1180036, 536720, 299042,
    44288, 10507268, 335940, 4397057, 704576, 8487552,
    1067024, 1115138, 7078656, 13639712, 3178497, 2236424]

instance : DecidableRel witness24.Adj := by unfold witness24; infer_instance

theorem witness24_edges : witness24.edgeFinset.card = 60 := by decide +kernel

theorem witness24_cycles :
    {S : witness24.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  apply exactly_one_copy (U := {0, 11}) (V := {1, 15}) (by decide) (by decide)
  · unfold uniqueCertificate
    decide +kernel
  · let p : Fin 4 → Fin 24 := ![0, 1, 11, 15]
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have h : ∀ i j, (cycleGraph 4).Adj i j → witness24.Adj (p i) (p j) := by
        dsimp only [p]
        decide +kernel
      exact fun {i j} => h i j
    · intro i j
      dsimp only [p]
      decide +revert

/-- Conditional on the catalogue's extremal number at order 24, this order admits one copy. -/
theorem witness24_above_extremal (hex : extremalNumber 24 (cycleGraph 4) = 59) :
    ∃ (G : SimpleGraph (Fin 24)) (d : DecidableRel G.Adj),
      extremalNumber 24 (cycleGraph 4) < (letI := d; G.edgeFinset.card) ∧
      {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  exact ⟨witness24, inferInstance, by rw [hex, witness24_edges]; decide, witness24_cycles⟩

def witness32 : SimpleGraph (Fin 32) :=
  fromRows ![537134094, 18874693, 67248259, 2281735217, 268968040, 6292120,
    34081042, 67176996, 3221275202, 537936288, 1074796553, 33625280,
    10513408, 268587028, 134492928, 2156069128, 285509760, 38838276,
    4800513, 76808272, 17434112, 29364258, 1109786656, 606638080,
    405864450, 675416128, 1216872580, 117456904, 1627463696, 310379009,
    339739904, 33032]

instance : DecidableRel witness32.Adj := by unfold witness32; infer_instance

theorem witness32_edges : witness32.edgeFinset.card = 93 := by decide +kernel

theorem witness32_cycles :
    {S : witness32.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  apply exactly_one_copy (U := {3, 8}) (V := {15, 31}) (by decide) (by decide)
  · unfold uniqueCertificate
    decide +kernel
  · let p : Fin 4 → Fin 32 := ![3, 15, 8, 31]
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have h : ∀ i j, (cycleGraph 4).Adj i j → witness32.Adj (p i) (p j) := by
        dsimp only [p]
        decide +kernel
      exact fun {i j} => h i j
    · intro i j
      dsimp only [p]
      decide +revert

/-- Conditional on the catalogue's extremal number at order 32, this order admits one copy. -/
theorem witness32_above_extremal (hex : extremalNumber 32 (cycleGraph 4) = 92) :
    ∃ (G : SimpleGraph (Fin 32)) (d : DecidableRel G.Adj),
      extremalNumber 32 (cycleGraph 4) < (letI := d; G.edgeFinset.card) ∧
      {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  exact ⟨witness32, inferInstance, by rw [hex, witness32_edges]; decide, witness32_cycles⟩

def witness33 : SimpleGraph (Fin 33) :=
  fromRows ![269484062, 4294979621, 33688067, 2214592849, 16843913, 8659138,
    1082132776, 263728, 545352, 4299178372, 134256784, 1073906756,
    539493634, 67223586, 402727680, 72363008, 19030032, 2149910532,
    2149187744, 51646720, 273448961, 549654528, 4306534912, 174063712,
    5402853392, 227016708, 2717949960, 310395904, 1745895425, 1411387392,
    5117052992, 4362469384, 3242197506]

instance : DecidableRel witness33.Adj := by unfold witness33; infer_instance

theorem witness33_edges : witness33.edgeFinset.card = 97 := by decide +kernel

theorem witness33_cycles :
    {S : witness33.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  apply exactly_one_copy (U := {1, 9}) (V := {2, 32}) (by decide) (by decide)
  · unfold uniqueCertificate
    decide +kernel
  · let p : Fin 4 → Fin 33 := ![1, 2, 9, 32]
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have h : ∀ i j, (cycleGraph 4).Adj i j → witness33.Adj (p i) (p j) := by
        dsimp only [p]
        decide +kernel
      exact fun {i j} => h i j
    · intro i j
      dsimp only [p]
      decide +revert

/-- Conditional on the catalogue's extremal number at order 33, this order admits one copy. -/
theorem witness33_above_extremal (hex : extremalNumber 33 (cycleGraph 4) = 96) :
    ∃ (G : SimpleGraph (Fin 33)) (d : DecidableRel G.Adj),
      extremalNumber 33 (cycleGraph 4) < (letI := d; G.edgeFinset.card) ∧
      {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  exact ⟨witness33, inferInstance, by rw [hex, witness33_edges]; decide, witness33_cycles⟩

def witness38 : SimpleGraph (Fin 38) :=
  fromRows ![4295230478, 41943365, 9663824003, 83887153, 1075847272, 17213489816,
    71001180434, 138428964, 34427404866, 537399712, 34360793097, 134419520,
    9135205888, 141742362640, 2148573316, 67461376, 17213851680, 138530064388,
    69262737409, 137442231040, 2452112384, 8595963920, 34521481344, 54538242,
    2227306504, 277938210, 8875180296, 4567599296, 6141509632, 70061920768,
    35165175828, 85917188160, 155021484033, 17249079300, 49392189472, 18257806592,
    140123570240, 73015107584]

instance : DecidableRel witness38.Adj := by unfold witness38; infer_instance

theorem witness38_edges : witness38.edgeFinset.card = 118 := by decide +kernel

theorem witness38_cycles :
    {S : witness38.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  apply exactly_one_copy (U := {5, 16}) (V := {25, 34}) (by decide) (by decide)
  · unfold uniqueCertificate
    decide +kernel
  · let p : Fin 4 → Fin 38 := ![5, 25, 16, 34]
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have h : ∀ i j, (cycleGraph 4).Adj i j → witness38.Adj (p i) (p j) := by
        dsimp only [p]
        decide +kernel
      exact fun {i j} => h i j
    · intro i j
      dsimp only [p]
      decide +revert

/-- If the two-copy property holds for all orders at least `N`, then `N ≥ 39`. -/
theorem threshold_lower_bound (hex : extremalNumber 38 (cycleGraph 4) = 117)
    (N : ℕ)
    (h : ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      2 ≤ {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard) :
    39 ≤ N := by
  by_contra! hN
  have excess : extremalNumber 38 (cycleGraph 4) < witness38.edgeFinset.card := by
    rw [hex, witness38_edges]
    decide
  have hc := h 38 (by omega) witness38 excess
  rw [witness38_cycles] at hc
  omega

end Erdos60Catalogue

#print axioms Erdos60Catalogue.at_most_one_copy
#print axioms Erdos60Catalogue.exactly_one_copy
#print axioms Erdos60Catalogue.witness24_above_extremal
#print axioms Erdos60Catalogue.witness32_above_extremal
#print axioms Erdos60Catalogue.witness33_above_extremal
#print axioms Erdos60Catalogue.witness38_cycles
#print axioms Erdos60Catalogue.threshold_lower_bound
