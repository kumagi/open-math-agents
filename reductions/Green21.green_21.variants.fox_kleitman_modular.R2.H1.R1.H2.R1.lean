import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1
import Mathlib

-- Reduction Green21.green_21.variants.fox_kleitman_modular.R2.H1.R1.H2.R1 of step Green21.green_21.variants.fox_kleitman_modular.R2.H1.R1.H2
-- Credit: @kumagi

/-!
# Long positive integer orbits for the repeated coefficient problem

Write A = −u₂. A monochromatic solution would read X + Y = A Z.
Use a coarse color at frequency (A−2)⁻¹ to orient the triple so Z
is close to zero from above. Further colors propagate this to all three
points through an arbitrarily long segment of the A-orbit. No modular
wrap remains on that segment.

A periodic dyadic scale with a fine subdivision forces each of X/Z and
Y/Z to be tiny, near one, or huge. Thus A Z/Z (using positive lifts)
is tiny, near one, near two, or huge. Each of these four ranges is
preserved by adding two pairs of coordinates. Coloring range membership
therefore forces the same behavior through the entire segment.

The four remaining inputs may choose their own length and precision K.
Only uniformity in p and the coefficient is required.
-/

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1_H2_R1

/-- Rapid contraction. -/
def H1 : Prop :=
  ∃ K C : ℕ, 4 ≤ K ∧ ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      let v := fun (x : (ZMod p)ˣ) (j : ℕ) => ((-(u 2 : ZMod p))^j * (x : ZMod p)).val
      let R := fun a b : ℕ => K * b ≤ a
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) →
        (∀ i, ∀ j ≤ K, K * v (x i) j < p) →
        (∀ i, ∀ j < K, R (v (x i) j) (v (x i) (j+1))) →
        v (x 0) 0 + v (x 1) 0 ≠ v (x 2) 1

/-- Ratios within 1/K of one. -/
def H2 : Prop :=
  ∃ K C : ℕ, 4 ≤ K ∧ ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      let v := fun (x : (ZMod p)ˣ) (j : ℕ) => ((-(u 2 : ZMod p))^j * (x : ZMod p)).val
      let R := fun a b : ℕ => K * b ≤ K * a + a ∧ K * a ≤ K * b + a
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) →
        (∀ i, ∀ j ≤ K, K * v (x i) j < p) →
        (∀ i, ∀ j < K, R (v (x i) j) (v (x i) (j+1))) →
        v (x 0) 0 + v (x 1) 0 ≠ v (x 2) 1

/-- Ratios within 1/K of two. -/
def H3 : Prop :=
  ∃ K C : ℕ, 4 ≤ K ∧ ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      let v := fun (x : (ZMod p)ˣ) (j : ℕ) => ((-(u 2 : ZMod p))^j * (x : ZMod p)).val
      let R := fun a b : ℕ => K * b ≤ 2 * (K * a) + a ∧ 2 * (K * a) ≤ K * b + a
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) →
        (∀ i, ∀ j ≤ K, K * v (x i) j < p) →
        (∀ i, ∀ j < K, R (v (x i) j) (v (x i) (j+1))) →
        v (x 0) 0 + v (x 1) 0 ≠ v (x 2) 1

/-- Rapid expansion. -/
def H4 : Prop :=
  ∃ K C : ℕ, 4 ≤ K ∧ ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      let v := fun (x : (ZMod p)ˣ) (j : ℕ) => ((-(u 2 : ZMod p))^j * (x : ZMod p)).val
      let R := fun a b : ℕ => K * a ≤ b
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) →
        (∀ i, ∀ j ≤ K, K * v (x i) j < p) →
        (∀ i, ∀ j < K, R (v (x i) j) (v (x i) (j+1))) →
        v (x 0) 0 + v (x 1) 0 ≠ v (x 2) 1

lemma bin_close {a b M p : ℕ} (hp : 0 < p)
    (h : M*a/p = M*b/p) : M*a < M*b+p := by
  have ht := Nat.lt_div_mul_add (a := M*a) hp
  rw [h] at ht
  exact lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

lemma scale_separate {a b M : ℕ} (hb : 0 < b)
    (hd : Nat.log 2 a < Nat.log 2 b)
    (h : Nat.log 2 a % (M+1) = Nat.log 2 b % (M+1)) : M*a ≤ b := by
  have hgap : M+1 ≤ Nat.log 2 b - Nat.log 2 a :=
    Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hd.le).mp h)
  calc
    _ ≤ 2^M * 2^(Nat.log 2 a + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
    _ ≤ 2^Nat.log 2 b := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_log_le_self _ hb.ne'

lemma scale_color (M : ℕ) (hm : 0 < M) :
    ∃ c : ℕ → Fin (M+1) × Fin (2*M), ∀ a b, 0 < a → 0 < b → c a = c b →
      M*a ≤ b ∨ M*b ≤ a ∨ (M*a ≤ M*b+b ∧ M*b ≤ M*a+b) := by
  have bin (a : ℕ) : M*a / 2^(Nat.log 2 a) < 2*M := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    rw [pow_succ] at h
    exact (Nat.mul_lt_mul_of_pos_left h hm).trans_eq (by ring)
  refine ⟨fun a => (⟨Nat.log 2 a % (M+1),Nat.mod_lt _ (by omega)⟩,⟨_,bin a⟩), ?_⟩
  intro a b ha hb he
  have h := congrArg (fun t => t.1.val) he
  rcases lt_trichotomy (Nat.log 2 a) (Nat.log 2 b) with hlt|heq|hgt
  · exact Or.inl (scale_separate hb hlt h)
  · have e : M*a / 2^(Nat.log 2 a) = M*b / 2^(Nat.log 2 b) :=
      congrArg (fun t => t.2.val) he
    rw [heq] at e
    have hw := Nat.pow_log_le_self 2 hb.ne'
    exact Or.inr (Or.inr ⟨(bin_close (by positivity) e).le.trans (Nat.add_le_add_left hw _),
      (bin_close (by positivity) e.symm).le.trans (Nat.add_le_add_left hw _)⟩)
  · exact Or.inr (Or.inl (scale_separate ha hgt h.symm))

lemma rescale_close {a b z M K : ℕ} (h : M*a ≤ M*b+z) (hk : 2*K ≤ M) :
    2*(K*a) ≤ 2*(K*b)+z := by
  rcases le_total a b with hab|hab
  · have := Nat.mul_le_mul_left K hab
    omega
  · have hh := Nat.mul_le_mul_right (a-b) hk
    rw [Nat.mul_sub, Nat.mul_sub] at hh
    have := Nat.mul_le_mul_left M hab
    have := Nat.mul_le_mul_left (2*K) hab
    rw [mul_assoc, mul_assoc] at hh
    omega

lemma four_ranges {x y z K₀ K₁ K₂ K₃ M : ℕ}
    (h₀ : 2*K₀ ≤ M) (h₁ : 2*K₁ ≤ M) (h₂ : 2*K₂ ≤ M) (h₃ : K₃ ≤ M)
    (hx : M*x ≤ z ∨ M*z ≤ x ∨ (M*x ≤ M*z+z ∧ M*z ≤ M*x+z))
    (hy : M*y ≤ z ∨ M*z ≤ y ∨ (M*y ≤ M*z+z ∧ M*z ≤ M*y+z)) :
    K₀*(x+y) ≤ z ∨
    (K₁*(x+y) ≤ K₁*z+z ∧ K₁*z ≤ K₁*(x+y)+z) ∨
    (K₂*(x+y) ≤ 2*(K₂*z)+z ∧ 2*(K₂*z) ≤ K₂*(x+y)+z) ∨
    K₃*z ≤ x+y := by
  have tiny {a K : ℕ} (ha : M*a ≤ z) (hk : 2*K ≤ M) : 2*(K*a) ≤ z := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right a hk).trans ha
  have hlarge := Nat.mul_le_mul_right z h₃
  simp only [mul_add]
  rcases hx with hx|hx|hx
  · rcases hy with hy|hy|hy
    · have := tiny hx h₀
      have := tiny hy h₀
      omega
    · omega
    · have := tiny hx h₁
      have := rescale_close hy.1 h₁
      have := rescale_close hy.2 h₁
      omega
  · omega
  · rcases hy with hy|hy|hy
    · have := tiny hy h₁
      have := rescale_close hx.1 h₁
      have := rescale_close hx.2 h₁
      omega
    · omega
    · have := rescale_close hx.1 h₂
      have := rescale_close hx.2 h₂
      have := rescale_close hy.1 h₂
      have := rescale_close hy.2 h₂
      omega

variable {p : ℕ} [Fact p.Prime]

lemma short_difference {a b W : ℕ} {z : ZMod p} (h : W*a < W*b+p)
    (hle : b ≤ a) (he : (a : ZMod p) - b = z) : W*z.val < p := by
  have hcast : ((a-b : ℕ) : ZMod p) = z := by rw [Nat.cast_sub hle,he]
  rw [← hcast,ZMod.val_natCast]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left W (Nat.mod_le _ _))
  rw [Nat.mul_sub]
  have := (Fact.out : p.Prime).pos
  omega

lemma orient (W : ℕ) (hw : 0 < W) {A : ZMod p} (ha : A-2 ≠ 0) :
    ∃ c : (ZMod p)ˣ → Fin (2*W), ∀ x y z : (ZMod p)ˣ,
      c x = c z → c y = c z → (x : ZMod p) + y = A * z →
        W*(z : ZMod p).val < p ∨ W*(-(z : ZMod p)).val < p := by
  let t (x : (ZMod p)ˣ) := (A-2)⁻¹ * x
  have hp := (Fact.out : p.Prime).pos
  have hbin (x) : 2*W*(t x).val / p < 2*W :=
    (Nat.div_lt_iff_lt_mul hp).mpr (Nat.mul_lt_mul_of_pos_left (t x).val_lt (by omega))
  refine ⟨fun x => ⟨_,hbin x⟩, ?_⟩
  intro x y z hx hy h
  have hdiff : (((t x).val + (t y).val : ℕ) : ZMod p) -
      (((t z).val + (t z).val : ℕ) : ZMod p) = z := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val,t]
    rw [← mul_add,h,← mul_add,← mul_sub,show A * (z : ZMod p) - (z + z : ZMod p) =
      (A-2) * z by ring,inv_mul_cancel_left₀ ha]
  have e₁ : 2*W*(t x).val / p = 2*W*(t z).val / p := congrArg Fin.val hx
  have e₂ : 2*W*(t y).val / p = 2*W*(t z).val / p := congrArg Fin.val hy
  rcases le_total ((t z).val+(t z).val) ((t x).val+(t y).val) with hle|hle
  · exact Or.inl (short_difference (by
      linarith [bin_close hp e₁,bin_close hp e₂]) hle hdiff)
  · have hneg := congrArg Neg.neg hdiff
    rw [neg_sub] at hneg
    exact Or.inr (short_difference (by
      linarith [bin_close hp e₁.symm,bin_close hp e₂.symm]) hle hneg)

omit [Fact p.Prime] in
/-- Small initial representatives for the last vertex suffice, provided
the three vertices agree on a sequence of threshold tests. -/
lemma lift_segment {L : ℕ} (hl : 4 ≤ L) (v : Fin 3 → ℕ → ℕ)
    (hstart : L*2^L * v 2 0 < p)
    (hflag : ∀ i, ∀ j ≤ L, L*2^(L-j) * v 2 j < p → L*2^(L-j) * v i j < p)
    (heq : ∀ j, v 0 j + v 1 j < p → v 0 j + v 1 j = v 2 (j+1)) :
    (∀ i, ∀ j ≤ L, L * v i j < p) ∧
      ∀ j < L, v 0 j + v 1 j = v 2 (j+1) := by
  have grow (j : ℕ) (hj : j < L)
      (hs : ∀ i, L * 2^(L-j) * v i j < p) :
      L * 2^(L-(j+1)) * (v 0 j + v 1 j) < p ∧ v 0 j + v 1 j < p := by
    have hx := hs 0
    have hy := hs 1
    rw [show L-j = L-(j+1)+1 by omega, pow_succ] at hx hy
    have ht : L * 2^(L-(j+1)) * (v 0 j + v 1 j) < p := by linarith
    exact ⟨ht,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) ht⟩
  have allSmall (j : ℕ) (hj : j ≤ L) : ∀ i, L * 2^(L-j) * v i j < p := by
    induction j with
    | zero => exact fun i => hflag i 0 hj (by simpa using hstart)
    | succ j ih =>
      obtain ⟨hs,ht⟩ := grow j hj (ih (by omega))
      rw [heq j ht] at hs
      exact fun i => hflag i _ hj hs
  constructor
  · intro i j hj
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
      (allSmall j hj i)
  · intro j hj
    exact heq j (grow j hj (allSmall j hj.le)).2

/-- A range defined by homogeneous linear inequalities is stable under
addition of pairs. Shared membership tests propagate it along the segment. -/
lemma propagate {K L : ℕ} (hk : K ≤ L) (v : Fin 3 → ℕ → ℕ)
    (hsum : ∀ j < L, v 0 j + v 1 j = v 2 (j+1))
    (R : ℕ → ℕ → Prop)
    (hadd : ∀ a b c d, R a b → R c d → R (a+c) (b+d))
    (hflag : ∀ i, ∀ j < L, R (v 2 j) (v 2 (j+1)) → R (v i j) (v i (j+1)))
    (hbase : R (v 2 0) (v 0 0 + v 1 0)) :
    ∀ i, ∀ j < K, R (v i j) (v i (j+1)) := by
  intro i j hj
  induction j generalizing i with
  | zero =>
    rw [hsum 0 (by omega)] at hbase
    exact hflag i 0 (by omega) hbase
  | succ j ih =>
    apply hflag i (j+1) (by omega)
    rw [← hsum (j+1) (by omega), ← hsum j (by omega)]
    exact hadd _ _ _ _ (ih 0 (by omega)) (ih 1 (by omega))

omit [Fact p.Prime] in
lemma decorate {α : Type} {K L C : ℕ} (hk : K ≤ L)
    (v : α → ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hadd : ∀ a b c d, R a b → R c d → R (a+c) (b+d))
    (hc : ∃ col : α → Fin C, ∀ x : Fin 3 → α, Function.Injective x →
      (∀ i j, col (x i) = col (x j)) →
      (∀ i, ∀ j ≤ K, K * v (x i) j < p) →
      (∀ i, ∀ j < K, R (v (x i) j) (v (x i) (j+1))) →
      v (x 0) 0 + v (x 1) 0 ≠ v (x 2) 1) :
    ∃ tag : α → Fin C × (Fin (L+1) → Bool),
      ∀ x : Fin 3 → α, Function.Injective x →
      (∀ i j, tag (x i) = tag (x j)) →
      (∀ i, ∀ j ≤ L, L * v (x i) j < p) →
      (∀ j < L, v (x 0) j + v (x 1) j = v (x 2) (j+1)) → 0 < L →
      ¬ R (v (x 2) 0) (v (x 0) 0 + v (x 1) 0) := by
  classical
  obtain ⟨col,hs⟩ := hc
  refine ⟨fun t => (col t,fun j => decide (R (v t j.val) (v t (j.val+1)))), ?_⟩
  intro x hinj hmono hsmall hsum hl hbase
  apply hs x hinj (fun i j => congrArg Prod.fst (hmono i j)) _ _ (hsum 0 hl)
  · intro i j hj
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (hsmall i j (hj.trans hk))
  · apply propagate hk (fun i => v (x i)) hsum R hadd _ hbase
    intro i j hj
    have e := congrFun (congrArg Prod.snd (hmono 2 i)) (⟨j,by omega⟩ : Fin (L+1))
    exact (decide_eq_decide.mp e).mp

/-- Symmetrize an oriented coloring. Only the third point needs an
initial size test. Its sign decides which copy of the palette to use. -/
lemma symmetrize {W : ℕ} (hw : 0 < W) {A : ZMod p} (ha : A-2 ≠ 0)
    {β : Type} [Fintype β] (d : (ZMod p)ˣ → β)
    (hd : ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
      (∀ i j, d (x i) = d (x j)) → W * (x 2 : ZMod p).val < p →
      (x 0 : ZMod p) + x 1 ≠ A * x 2) :
    ∃ col : (ZMod p)ˣ → Fin (2*W * (Fintype.card β * Fintype.card β)),
      ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) → (x 0 : ZMod p) + x 1 ≠ A * x 2 := by
  obtain ⟨c,hc⟩ := orient W hw ha
  let e := Fintype.equivFin β
  refine ⟨fun t => finProdFinEquiv (c t,finProdFinEquiv (e (d t),e (d (-t)))), ?_⟩
  intro x hinj hm he
  have eq (i j : Fin 3) := finProdFinEquiv.injective (hm i j)
  have eq' (i j : Fin 3) := finProdFinEquiv.injective (congrArg Prod.snd (eq i j))
  rcases hc (x 0) (x 1) (x 2) (congrArg Prod.fst (eq 0 2)) (congrArg Prod.fst (eq 1 2)) he with h|h
  · exact hd x hinj (fun i j => e.injective (congrArg Prod.fst (eq' i j))) h he
  · apply hd (fun i => -x i) (fun _ _ hij => hinj (neg_injective hij))
      (fun i j => e.injective (congrArg Prod.snd (eq' i j))) (by simpa using h)
    simp only [Units.val_neg, ← neg_add, he, mul_neg]


theorem main : H1 → H2 → H3 → H4 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1.H2 := by
  rintro ⟨K₀,C₀,h₀,H₀⟩ ⟨K₁,C₁,h₁,H₁⟩ ⟨K₂,C₂,h₂,H₂⟩ ⟨K₃,C₃,h₃,H₃⟩
  let L := K₀ + K₁ + K₂ + K₃
  have hl : 4 ≤ L := by unfold L; omega
  let M := 2*L
  let W := L*2^L
  let T := fun C : ℕ => Fin C × (Fin (L+1) → Bool)
  let B := (Fin (M+1) × Fin (2*M)) × (Fin (L+1) → Bool) ×
    T C₀ × T C₁ × T C₂ × T C₃
  refine ⟨2*W * (Fintype.card B * Fintype.card B), ?_⟩
  intro p hp big u u₀ u₁ u₂ subs height
  let : Fact p.Prime := ⟨hp⟩
  let A := -(u 2 : ZMod p)
  have ha : A-2 ≠ 0 := by
    have h := subs Finset.univ Finset.univ_nonempty
    rw [Fin.sum_univ_three, u₀,u₁,Units.val_one] at h
    change -(u 2 : ZMod p) - 2 ≠ 0
    rw [show -(u 2 : ZMod p) - 2 = -(1+1+(u 2 : ZMod p)) by ring]
    exact neg_ne_zero.mpr h
  let v := fun (t : (ZMod p)ˣ) (j : ℕ) => (A^j * (t : ZMod p)).val
  have vzero (t : (ZMod p)ˣ) : v t 0 = (t : ZMod p).val := by simp [v]
  obtain ⟨d₀,hd₀⟩ := decorate (p := p) (K := K₀) (L := L) (by unfold L; omega) v
    (fun a b => K₀ * b ≤ a)
    (by intro a b c d h h'; simp only [mul_add]; omega)
    (H₀ p hp big u u₀ u₁ u₂ subs height)
  obtain ⟨d₁,hd₁⟩ := decorate (p := p) (K := K₁) (L := L) (by unfold L; omega) v
    (fun a b => K₁ * b ≤ K₁ * a + a ∧ K₁ * a ≤ K₁ * b + a)
    (by intro a b c d h h'; simp only [mul_add]; omega)
    (H₁ p hp big u u₀ u₁ u₂ subs height)
  obtain ⟨d₂,hd₂⟩ := decorate (p := p) (K := K₂) (L := L) (by unfold L; omega) v
    (fun a b => K₂ * b ≤ 2 * (K₂ * a) + a ∧ 2 * (K₂ * a) ≤ K₂ * b + a)
    (by intro a b c d h h'; simp only [mul_add]; omega)
    (H₂ p hp big u u₀ u₁ u₂ subs height)
  obtain ⟨d₃,hd₃⟩ := decorate (p := p) (K := K₃) (L := L) (by unfold L; omega) v
    (fun a b => K₃ * a ≤ b)
    (by intro a b c d h h'; simp only [mul_add]; omega)
    (H₃ p hp big u u₀ u₁ u₂ subs height)
  obtain ⟨s,hs⟩ := scale_color M (by unfold M; omega)
  let d : (ZMod p)ˣ → B := fun t =>
    (s (v t 0),fun j : Fin (L+1) => decide (L*2^(L-j.val) * v t j.val < p),
      d₀ t,d₁ t,d₂ t,d₃ t)
  have hd : ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
      (∀ i j, d (x i) = d (x j)) → W * (x 2 : ZMod p).val < p →
      (x 0 : ZMod p) + x 1 ≠ A * x 2 := by
    intro x hinj hm hsmall he
    have hint (j : ℕ) (h : v (x 0) j + v (x 1) j < p) :
        v (x 0) j + v (x 1) j = v (x 2) (j+1) := by
      unfold v at h ⊢
      rw [← ZMod.val_add_of_lt h, ← mul_add, he, pow_succ, mul_assoc]
    obtain ⟨hseg,hsum⟩ := lift_segment (p := p) hl (fun i => v (x i))
      (by rw [vzero]; exact hsmall) (by
        intro i j hj
        have e := congrFun (congrArg (fun b : B => b.2.1) (hm 2 i)) (⟨j,by omega⟩ : Fin (L+1))
        exact (decide_eq_decide.mp e).mp) hint
    have pos (i : Fin 3) : 0 < v (x i) 0 := by
      rw [vzero]
      exact ZMod.val_pos.mpr (x i).ne_zero
    have same (i : Fin 3) : s (v (x i) 0) = s (v (x 2) 0) :=
      congrArg Prod.fst (hm i 2)
    have e := four_ranges (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (M := M)
      (by unfold M L; omega) (by unfold M L; omega)
      (by unfold M L; omega) (by unfold M L; omega)
      (hs _ _ (pos 0) (pos 2) (same 0)) (hs _ _ (pos 1) (pos 2) (same 1))
    rcases e with e|e|e|e
    · exact hd₀ x hinj (fun i j => congrArg (fun b : B => b.2.2.1) (hm i j))
        hseg hsum (by omega) e
    · exact hd₁ x hinj (fun i j => congrArg (fun b : B => b.2.2.2.1) (hm i j))
        hseg hsum (by omega) e
    · exact hd₂ x hinj (fun i j => congrArg (fun b : B => b.2.2.2.2.1) (hm i j))
        hseg hsum (by omega) e
    · exact hd₃ x hinj (fun i j => congrArg (fun b : B => b.2.2.2.2.2) (hm i j))
        hseg hsum (by omega) e
  obtain ⟨col,hcol⟩ := symmetrize (W := W) (by unfold W; positivity) ha d hd
  refine ⟨col, ?_⟩
  intro x hinj hmono he
  apply hcol x hinj hmono
  rw [show A = -(u 2 : ZMod p) from rfl,neg_mul]
  exact eq_neg_of_add_eq_zero_left he

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1_H2_R1
