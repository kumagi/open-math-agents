import Mathlib.RingTheory.Length

namespace SerrePrincipal

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem finiteLength_ker_pow (f : Module.End R M)
    (hf : IsFiniteLength R (LinearMap.ker f)) (n : ℕ) :
    IsFiniteLength R (LinearMap.ker (f ^ n)) := by
  induction n with
  | zero =>
    have h : LinearMap.ker (f ^ 0) = ⊥ := by
      rw [pow_zero]
      exact LinearMap.ker_id
    rw [h, ← Module.length_ne_top_iff, Module.length_eq_zero]
    decide
  | succ n ih =>
    let g : LinearMap.ker (f ^ (n+1)) →ₗ[R] LinearMap.ker (f ^ n) :=
      f.restrict (fun x hx => by simpa only [LinearMap.mem_ker, pow_succ,
        Module.End.mul_apply] using hx)
    let i : LinearMap.ker g →ₗ[R] LinearMap.ker f :=
      ((LinearMap.ker (f ^ (n+1))).subtype.comp (LinearMap.ker g).subtype).codRestrict
        (LinearMap.ker f) (fun x => by
          have hx := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
          exact LinearMap.mem_ker.mpr hx)
    have hi : Function.Injective i := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f => (z : M)) h))
    have hk := IsFiniteLength.of_injective (f := i) hf hi
    have hr : IsFiniteLength R (LinearMap.range g) :=
      IsFiniteLength.of_injective (f := (LinearMap.range g).subtype) ih
        (Submodule.subtype_injective _)
    have h := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
    rw [← Module.length_ne_top_iff] at hk hr ⊢
    rw [h]
    exact fun h => (ENat.add_eq_top.mp h).elim hk hr

theorem finiteLength_end_eq (f : Module.End R M)
    (hf : IsFiniteLength R M) :
    Module.length R (LinearMap.ker f) = Module.length R (M ⧸ LinearMap.range f) := by
  have hker := Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have him := Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  have hr : IsFiniteLength R (LinearMap.range f) :=
    IsFiniteLength.of_injective (f := (LinearMap.range f).subtype) hf
      (Submodule.subtype_injective _)
  apply ENat.add_left_injective_of_ne_top (Module.length_ne_top_iff.mpr hr)
  calc
    _ = Module.length R M := hker.symm
    _ = _ := him.trans (add_comm _ _)

/-- An endomorphism of a Noetherian module with finite length kernel has kernel length
at most its cokernel length. -/
theorem ker_length_le_coker_length (f : Module.End R M) [IsNoetherian R M]
    (hf : IsFiniteLength R (LinearMap.ker f)) :
    Module.length R (LinearMap.ker f) ≤ Module.length R (M ⧸ LinearMap.range f) := by
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
  let T := LinearMap.ker (f ^ (n+1))
  have hpre : T.comap f = T := by
    change LinearMap.ker ((f^(n+1)).comp f) = LinearMap.ker (f^(n+1))
    rw [← Module.End.mul_eq_comp, ← pow_succ]
    exact (hn _ (by omega)).symm.trans (hn _ (by omega))
  let g : Module.End R T := f.restrict (fun x hx => by
    change x ∈ T.comap f
    rwa [hpre])
  have hT : IsFiniteLength R T := finiteLength_ker_pow f hf _
  let i : LinearMap.ker f →ₗ[R] LinearMap.ker g :=
    ((LinearMap.ker f).subtype.codRestrict T (fun x =>
      f.iterateKer.monotone (show 1 ≤ n+1 by omega) (by simp))).codRestrict _ (fun x =>
        LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.property)))
  have hi : Function.Injective i := fun x y h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker g => (z.val : M)) h)
  let j : T →ₗ[R] M ⧸ LinearMap.range f := (LinearMap.range f).mkQ.comp T.subtype
  have hj : LinearMap.ker j = LinearMap.range g := by
    ext x
    change ((LinearMap.range f).mkQ (x : M) = 0) ↔ x ∈ LinearMap.range g
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      have hyt : y ∈ T.comap f := by
        change f y ∈ T
        rw [hy]
        exact x.property
      rw [hpre] at hyt
      exact ⟨⟨y, hyt⟩, Subtype.ext hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  let q := (LinearMap.range g).liftQ j hj.ge
  have hq : Function.Injective q :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hj.le)
  exact (Module.length_le_of_injective i hi).trans
    ((finiteLength_end_eq g hT).le.trans (Module.length_le_of_injective q hq))

private theorem finiteLength_coker_pow (f : Module.End R M)
    (hf : IsFiniteLength R (M ⧸ LinearMap.range f)) (n : ℕ) :
    IsFiniteLength R (M ⧸ LinearMap.range (f ^ n)) := by
  induction n with
  | zero =>
    have h : LinearMap.range (f ^ 0) = ⊤ := by
      rw [pow_zero]
      exact LinearMap.range_id
    rw [h, ← Module.length_ne_top_iff, Module.length_eq_zero]
    decide
  | succ n ih =>
    let P := LinearMap.range (f ^ (n+1))
    let Q := LinearMap.range (f ^ n)
    have hPQ : P ≤ Q := by
      dsimp [P, Q]
      rw [pow_succ, Module.End.mul_eq_comp]
      exact LinearMap.range_comp_le_range _ _
    let g := Submodule.factor hPQ
    let u := P.mkQ.comp (f^n)
    have hu : LinearMap.range f ≤ LinearMap.ker u := by
      rintro _ ⟨x, rfl⟩
      change P.mkQ ((f^n) (f x)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, by rw [pow_succ, Module.End.mul_apply]⟩
    have hgu : LinearMap.range u = LinearMap.ker g := by
      ext z
      obtain ⟨y, rfl⟩ := P.mkQ_surjective z
      rw [LinearMap.mem_ker, Submodule.factor_mk, Submodule.mkQ_apply Q,
        Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨x,hx⟩
        change P.mkQ ((f^n) x) = P.mkQ y at hx
        have hd : (f^n) x - y ∈ P := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hx, sub_self]
        have hy := Q.sub_mem (show (f^n) x ∈ Q from ⟨x,rfl⟩) (hPQ hd)
        rwa [sub_sub_cancel] at hy
      · rintro ⟨x,rfl⟩
        exact ⟨x,rfl⟩
    let j := (LinearMap.range f).liftQ u hu
    have hj : LinearMap.range j = LinearMap.ker g := by
      rw [Submodule.range_liftQ, hgu]
    have hsurj : Function.Surjective j.rangeRestrict := j.surjective_rangeRestrict
    have hk : IsFiniteLength R (LinearMap.ker g) := by
      rw [← hj]
      exact hf.of_surjective hsurj
    have h := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
      (Submodule.subtype_injective _) (Submodule.factor_surjective hPQ)
      (LinearMap.exact_subtype_ker_map _)
    rw [← Module.length_ne_top_iff] at hk ih ⊢
    rw [h]
    exact fun h' => (ENat.add_eq_top.mp h').elim hk ih

/-- On a Noetherian module, a finite-length cokernel forces a finite-length kernel. -/
theorem finiteLength_ker_of_coker (f : Module.End R M) [IsNoetherian R M]
    (hf : IsFiniteLength R (M ⧸ LinearMap.range f)) :
    IsFiniteLength R (LinearMap.ker f) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (f.eventually_disjoint_ker_pow_range_pow)
  let k := max n 1
  have hdisj := hn k (le_max_left _ _)
  let Q := LinearMap.range (f ^ k)
  let g := Q.mkQ.comp (LinearMap.ker f).subtype
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    change (x : M) = 0
    have h1 : (x : M) ∈ LinearMap.ker (f ^ k) :=
      f.iterateKer.monotone (le_max_right _ _) (by simp)
    have h2 : (x : M) ∈ Q := by
      have hx' := LinearMap.mem_ker.mp hx
      change Q.mkQ (x : M) = 0 at hx'
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
    exact Submodule.disjoint_def.mp hdisj _ h1 h2
  exact (finiteLength_coker_pow f hf k).of_injective hg

/-- The length inequality for an endomorphism of a Noetherian module,
with both lengths allowed to take the value infinity. -/
theorem end_ker_length_le_coker_length (f : Module.End R M) [IsNoetherian R M] :
    Module.length R (LinearMap.ker f) ≤ Module.length R (M ⧸ LinearMap.range f) := by
  by_cases h : Module.length R (M ⧸ LinearMap.range f) = ⊤
  · rw [h]
    exact le_top
  · exact ker_length_le_coker_length f (finiteLength_ker_of_coker f (Module.length_ne_top_iff.mp h))

end SerrePrincipal

#print axioms SerrePrincipal.ker_length_le_coker_length

#print axioms SerrePrincipal.end_ker_length_le_coker_length
