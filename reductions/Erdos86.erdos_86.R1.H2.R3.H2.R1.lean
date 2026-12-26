import OMAReductions.R_Erdos86_erdos_86_R1_H2_R3

/-!
# A finite second-moment test for square-free cubes

A pair of exits from a vertex permits at most one continuation across their
square. Summing this local restriction over the selected neighbors yields
H1, proved below as walks. Summing again and reversing the walks gives
3 ∑ d² ≤ (2m+1) ∑ d. A high-density graph must therefore have
4δ² < mean (2d/m-1)² < 1/3 - δ in sufficiently large dimension.

The residual test H2 needs only one dimension per tolerance and only
edge maximizers within that window. Face averaging from the first
reduction propagates a successful test to all higher dimensions.
-/

-- Reduction Erdos86.erdos_86.R1.H2.R3.H2.R1 of step Erdos86.erdos_86.R1.H2.R3.H2
-- Credit: @kumagi

namespace OMA.R_Erdos86_erdos_86_R1_H2_R3_H2_R1

open Finset SimpleGraph Filter
open scoped Classical

/-- A bound on the number of walks of length two from any vertex. -/
def H1 : Prop := ∀ m : ℕ, ∀ G : SimpleGraph (Fin m → Bool),
    G ≤ hypercube m → ¬ cycleGraph 4 ⊑ G → ∀ x,
      2 * (∑ y ∈ G.neighborFinset x, (G.degree y : ℝ)) + (G.degree x : ℝ)^2 ≤
        (2 * (m : ℝ) + 1) * G.degree x

/-- Only one finite dimension per tolerance, and only maximum graphs
with half-centered second moment in the specified window. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 93 / 1000 → ∃ m : ℕ, 3 / δ < m ∧
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m → ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J →
        J.edgeSet.ncard ≤ G.edgeSet.ncard) →
      let T := ∑ x, (2 * (G.degree x : ℝ) - m)^2
      4 * δ^2 * (m : ℝ)^2 * 2^m < T → 3 * T < (1 - 3 * δ) * (m : ℝ)^2 * 2^m →
        2 * (G.edgeSet.ncard : ℝ) ≤ (1 / 2 + δ) * m * 2^m

-- The four_cycle construction is from the ancestor R1.
private lemma four_cycle {V : Type} (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := cd.ne
  have ne₄ := da.ne
  exact ⟨⟨⟨f,by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm
      | exfalso; revert e; decide⟩,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]⟩⟩



/- At a selected corner at most one of its two continuations can be present.
The diagonal accounts for the possibility of immediately walking back. -/
set_option maxHeartbeats 1200000 in
theorem walks : H1 := by
  intro m G hg free x
  let f (z : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
    fun j => if i = j then !(z j) else z j
  let S (z : Fin m → Bool) := univ.filter fun i => G.Adj z (f z i)
  have inj (z) : Function.Injective (f z) := by
    intro i j h
    by_contra ne
    have bad := congrFun h i
    simp [f, Ne.symm ne] at bad
  have image (z) : (S z).image (f z) = G.neighborFinset z := by
    ext y
    rw [mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi⟩ := card_eq_one.mp (hypercube_adj.mp (hg h))
      have eq : f z i = y := by
        funext j
        have ij : z j ≠ y j ↔ j = i := by
          have t := Finset.ext_iff.mp hi j
          simpa using t
        by_cases e : i = j
        · subst j
          have ne := ij.mpr rfl
          simp only [f, if_pos rfl]
          exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ ne
        · simpa [f, e] using (not_not.mp (mt ij.mp (Ne.symm e)))
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [eq]⟩, eq⟩
  have deg (z) : (S z).card = G.degree z := by
    rw [← card_neighborFinset_eq_degree, ← image, card_image_of_injective _ (inj z)]
  let a (i j : Fin m) : ℝ := if j ∈ S (f x i) then 1 else 0
  have pair (i) (hi : i ∈ S x) (j) (hj : j ∈ S x) :
      a i j + a j i ≤ 1 + if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp only [a]
      split <;> norm_num
    rw [if_neg e]
    have no (u : j ∈ S (f x i)) (v : i ∈ S (f x j)) : False := by
      have comm : f (f x i) j = f (f x j) i := by
        funext k
        by_cases h : i = k <;> by_cases h' : j = k <;> simp [f,h,h']
      have ne : x ≠ f (f x i) j := by
        intro bad
        have b := congrFun bad i
        simp [f, Ne.symm e] at b
      have c : G.Adj (f x j) (f (f x i) j) := by
        rw [comm]
        exact (mem_filter.mp v).2
      exact free (four_cycle G (mem_filter.mp hi).2 (mem_filter.mp u).2 c.symm
        (mem_filter.mp hj).2.symm ne (fun h => e (inj x h)))
    by_cases u : j ∈ S (f x i)
    · simp [a,u, show i ∉ S (f x j) from no u]
    · simp only [a, if_neg u]
      split <;> norm_num
  have twice := sum_le_sum (s := S x) fun i hi =>
    sum_le_sum (s := S x) fun j hj => pair i hi j hj
  simp only [sum_add_distrib] at twice
  rw [sum_comm (f := fun i j => a j i)] at twice
  have diag : (∑ i ∈ S x, ∑ j ∈ S x, if i = j then (1 : ℝ) else 0) = G.degree x := by
    simp [sum_ite_eq, deg]
  rw [diag] at twice
  simp only [sum_const, nsmul_eq_mul, mul_one, deg] at twice
  have step (i : Fin m) : (G.degree (f x i) : ℝ) + G.degree x ≤
      (m : ℝ) + ∑ j ∈ S x, a i j := by
    have b := card_le_univ (S x ∪ S (f x i))
    rw [Fintype.card_fin] at b
    have t := card_union_add_card_inter (S x) (S (f x i))
    rw [deg, deg] at t
    have inter : (S x).filter (fun j => j ∈ S (f x i)) = S x ∩ S (f x i) := by
      ext j
      simp
    simp only [a, sum_boole, inter]
    exact_mod_cast (show G.degree (f x i) + G.degree x ≤ m + (S x ∩ S (f x i)).card by omega)
  have tot := sum_le_sum (s := S x) fun i _ => step i
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, deg] at tot
  rw [← image, sum_image (inj x).injOn]
  linarith

theorem moment (h : H1) {m : ℕ} (G : SimpleGraph (Fin m → Bool))
    (hg : G ≤ hypercube m) (free : ¬ cycleGraph 4 ⊑ G) :
    3 * (∑ x, (G.degree x : ℝ)^2) ≤ (2 * (m : ℝ) + 1) * ∑ x, (G.degree x : ℝ) := by
  have reversal : (∑ x, ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ)) =
      ∑ x, (G.degree x : ℝ)^2 := by
    simp only [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
    rw [← sum_filter, ← neighborFinset_eq_filter, sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
  have all := sum_le_sum (s := univ) fun x _ => h m G hg free x
  rw [sum_add_distrib, ← mul_sum, reversal, ← mul_sum] at all
  linarith

private lemma handshake {m : ℕ} (G : SimpleGraph (Fin m → Bool)) :
    (∑ x, (G.degree x : ℝ)) = 2 * G.edgeSet.ncard := by
  have e : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [e]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- In particular the local argument alone gives an unconditional density
bound of (2m+1)/(3m) when m is positive. -/
theorem finite_bound {m : ℕ} (G : SimpleGraph (Fin m → Bool))
    (hg : G ≤ hypercube m) (fr : ¬ cycleGraph 4 ⊑ G) :
    6 * (G.edgeSet.ncard : ℝ) ≤ (2 * (m : ℝ) + 1) * 2^m := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => (G.degree x : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at cs
  have size : (Fintype.card (Fin m → Bool) : ℝ) = 2^m := by simp
  rw [size, handshake] at cs
  have mom := moment walks G hg fr
  rw [handshake] at mom
  by_cases z : G.edgeSet.ncard = 0
  · rw [z, Nat.cast_zero, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < G.edgeSet.ncard by positivity)
  linarith only [cs, mul_le_mul_of_nonneg_right mom (show 0 ≤ (2 : ℝ)^m by positivity)]

private lemma max_graph (m : ℕ) :
    ∃ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m ∧ ¬ cycleGraph 4 ⊑ G ∧
      ∀ J : SimpleGraph (Fin m → Bool), J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J →
        J.edgeSet.ncard ≤ G.edgeSet.ncard := by
  let s := univ.filter fun J : SimpleGraph (Fin m → Bool) =>
    J ≤ hypercube m ∧ ¬ cycleGraph 4 ⊑ J
  have hn : s.Nonempty := by
    refine ⟨⊥, mem_filter.mpr ⟨mem_univ _, bot_le, ?_⟩⟩
    rintro ⟨f⟩
    exact f.toHom.map_rel' (show (cycleGraph 4).Adj 0 1 by decide)
  obtain ⟨G, hG, h⟩ := exists_max_image s (fun J => J.edgeSet.ncard) hn
  exact ⟨G, (mem_filter.mp hG).2.1, (mem_filter.mp hG).2.2, fun J hj fj =>
    h J (mem_filter.mpr ⟨mem_univ _, hj, fj⟩)⟩

/- A counterexample at a single dimension must have substantial fluctuation
about half degree, yet cannot have too much. The two estimates use different
ingredients, a tangent to the square and the count of walks respectively. -/
set_option maxHeartbeats 800000 in
theorem window (h : H1) {m : ℕ} {δ : ℝ} (hd : 0 < δ) (hs : δ < 93 / 1000) (hm : 3 / δ < m)
    (G : SimpleGraph (Fin m → Bool)) (hg : G ≤ hypercube m) (fr : ¬ cycleGraph 4 ⊑ G)
    (excess : (1 / 2 + δ) * m * 2^m < 2 * (G.edgeSet.ncard : ℝ)) :
    let T := ∑ x, (2 * (G.degree x : ℝ) - m)^2
    4 * δ^2 * (m : ℝ)^2 * 2^m < T ∧ 3 * T < (1 - 3 * δ) * (m : ℝ)^2 * 2^m := by
  have gap : 3 < (m : ℝ) * δ := (div_lt_iff₀ hd).mp hm
  have h1 : 1 < (m : ℝ) := by nlinarith
  have hp : (0 : ℝ) < m := by linarith
  have size : (Fintype.card (Fin m → Bool) : ℝ) = 2^m := by simp
  rw [← handshake G] at excess
  dsimp only
  constructor
  · have tangent (x) :
        8 * δ * (m : ℝ) * G.degree x - (4 * δ + 4 * δ^2) * (m : ℝ)^2 ≤
          (2 * (G.degree x : ℝ) - m)^2 := by
      linarith [sq_nonneg (2 * (G.degree x : ℝ) - m - 2 * δ * m)]
    have low := sum_le_sum (s := univ) fun x _ => tangent x
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, size] at low
    linarith only [low, mul_lt_mul_of_pos_left excess (show 0 < δ * m by positivity)]
  · have expn (x) : (2 * (G.degree x : ℝ) - m)^2 =
        4 * (G.degree x : ℝ)^2 - 4 * m * (G.degree x : ℝ) + (m : ℝ)^2 := by ring
    simp_rw [expn]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul, size]
    have t : 2 + 4 * δ < (m : ℝ) * δ := by linarith
    linarith only [moment h G hg fr,
      mul_lt_mul_of_pos_left excess (sub_pos.mpr h1),
      mul_lt_mul_of_pos_right t (show 0 < (m : ℝ) * 2^m by positivity)]

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R3.H2 := by
  intro h cert ε he hs
  obtain ⟨m, hm, test⟩ := cert (ε / 2) (by positivity) (by linarith)
  have hm' : 0 < m := by
    have : (0 : ℝ) < m := by linarith [show 0 < 3 / (ε / 2) by positivity]
    exact_mod_cast this
  obtain ⟨F, hf, ff, best⟩ := max_graph m
  have cap : 2 * (F.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε / 2) * m * 2^m := by
    by_contra! bad
    obtain ⟨lo,hi⟩ := window h (by positivity) (by linarith) hm F hf ff bad
    exact bad.not_ge (test F hf ff best lo hi)
  have each (J : SimpleGraph (Fin m → Bool)) (hj : J ≤ hypercube m) (fj : ¬ cycleGraph 4 ⊑ J) :
      2 * (J.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε / 2) * m * 2^m :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best J hj fj)) (by norm_num)) cap
  filter_upwards [eventually_ge_atTop m] with n hn
  intro G hg fr _
  have bound := OMA.R_Erdos86_erdos_86_R1.face_averaging m hm' _ each n hn G hg fr
  have pn := hm'.trans_le hn
  have pow : (2 : ℝ)^n = 2 * 2^(n - 1 : ℕ) := by
    rw [← pow_succ', Nat.sub_add_cancel pn]
  rw [pow] at bound
  linarith [show (0 : ℝ) < ε * n * 2^(n - 1 : ℕ) by positivity]


end OMA.R_Erdos86_erdos_86_R1_H2_R3_H2_R1
