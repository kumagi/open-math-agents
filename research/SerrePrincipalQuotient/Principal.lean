import TwoTerm
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex MonoidalCategory

namespace SerrePrincipal

universe u
variable {R : Type u} [CommRing R]

noncomputable section

variable {A B : ModuleCat.{u} R}

abbrev tor (M N : ModuleCat.{u} R) (i : ℕ) :=
  ((Tor (ModuleCat.{u} R) i).obj M).obj N

abbrev tensorFunctor (M : ModuleCat.{u} R) :=
  (tensoringLeft (ModuleCat.{u} R)).obj M

def derivedComplex (M : ModuleCat.{u} R) (f : A ⟶ B) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((tensorFunctor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (twoTerm f)

def torHomology (M : ModuleCat.{u} R) (f : A ⟶ B) [Mono f] [Projective A] [Projective B]
    (i : ℕ) : tor M (Q f) i ≅ (derivedComplex M f).homology i :=
  (resolution f).isoLeftDerivedObj (tensorFunctor M) i

@[simp] theorem derivedComplex_d (M : ModuleCat.{u} R) (f : A ⟶ B) :
    (derivedComplex M f).d 1 0 = (tensorFunctor M).map f := by
  change (tensorFunctor M).map ((twoTerm f).d 1 0) = _
  rw [twoTerm_d]
  rfl

@[simp] theorem derivedComplex_d2 (M : ModuleCat.{u} R) (f : A ⟶ B) :
    (derivedComplex M f).d 2 1 = 0 := by
  change (tensorFunctor M).map ((twoTerm f).d 2 1) = _
  rw [twoTerm_d2, Functor.map_zero]
  rfl

def torZero (M : ModuleCat.{u} R) (f : A ⟶ B) [Mono f] [Projective A] [Projective B] :
    tor M (Q f) 0 ≅ cokernel ((tensorFunctor M).map f) := by
  let K := derivedComplex M f
  have e : K.opcycles 0 ≅ cokernel (K.d 1 0) :=
    IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp))
      (colimit.isColimit _)
  exact torHomology M f 0 ≪≫ (ChainComplex.isoHomologyι₀ K) ≪≫ e ≪≫ cokernelIsoOfEq (derivedComplex_d M f)

def torOne (M : ModuleCat.{u} R) (f : A ⟶ B) [Mono f] [Projective A] [Projective B] :
    tor M (Q f) 1 ≅ kernel ((tensorFunctor M).map f) := by
  let K := derivedComplex M f
  have e : K.cycles 1 ≅ kernel (K.d 1 0) :=
    IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 1 0 (by simp))
      (limit.isLimit _)
  exact torHomology M f 1 ≪≫ (K.isoHomologyπ 2 1 (by simp) (derivedComplex_d2 M f)).symm
    ≪≫ e ≪≫ kernelIsoOfEq (derivedComplex_d M f)

theorem torHigherZero (M : ModuleCat.{u} R) (f : A ⟶ B) [Mono f] [Projective A] [Projective B]
    (i : ℕ) : IsZero (tor M (Q f) (i+2)) :=
  IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _
    ((tensorFunctor M).map_isZero (twoTermX_zero f i))) (torHomology M f (i+2))

variable {M : Type u} [AddCommGroup M] [Module R M]

def scalarEnd (a : R) : Module.End R M := a • LinearMap.id

abbrev scalar (a : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (scalarEnd a)

private theorem scalar_tensor (a : R) :
    (tensorFunctor (ModuleCat.of R M)).map (scalar a) ≫ (ρ_ (ModuleCat.of R M)).hom =
      (ρ_ (ModuleCat.of R M)).hom ≫ ModuleCat.ofHom (scalarEnd (M := M) a) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m r
  change (a*r) • m = a • (r • m)
  rw [mul_smul]

variable (M) (a : R)

theorem intersection_formula (ha : Function.Injective (scalarEnd (M := R) a)) :
    Module.intersectionMultiplicity R M (Q (scalar a)) =
      ((Module.length R (M ⧸ LinearMap.range (scalarEnd (M := M) a))).toNat : ℤ) -
        (Module.length R (LinearMap.ker (scalarEnd (M := M) a))).toNat := by
  let : Mono (scalar a) := (ModuleCat.mono_iff_injective _).mpr ha
  let X := ModuleCat.of R M
  let f := scalar a
  let g := ModuleCat.ofHom (scalarEnd (M := M) a)
  let e := ρ_ X
  have hcomm : (tensorFunctor X).map f ≫ e.hom = e.hom ≫ g := scalar_tensor a
  have cokerIso := torZero X f ≪≫ cokernel.mapIso _ _ e e hcomm ≪≫
    ModuleCat.cokernelIsoRangeQuotient g
  have kerIso := torOne X f ≪≫ kernel.mapIso _ _ e e hcomm ≪≫ ModuleCat.kernelIsoKer g
  have zeroLen (i : ℕ) : Module.length R (tor X (Q f) (i+2)) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp (torHigherZero X f i)
    exact Module.length_eq_zero
  unfold Module.intersectionMultiplicity
  rw [finsum_eq_sum_of_support_subset (s := {0,1})]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    change (-1 : ℤ)^0 * ((Module.length R (tor X (Q f) 0)).toNat : ℤ) +
      (-1 : ℤ)^1 * ((Module.length R (tor X (Q f) 1)).toNat : ℤ) = _
    rw [cokerIso.toLinearEquiv.length_eq, kerIso.toLinearEquiv.length_eq]
    simp [sub_eq_add_neg, g]
  · intro i hi
    rcases i with _ | _ | i
    · simp
    · simp
    · exfalso
      apply hi
      change (-1 : ℤ)^(i+2) * ((Module.length R (tor X (Q f) (i+2))).toNat : ℤ) = 0
      rw [zeroLen]
      simp

theorem principal_nonnegative [IsNoetherian R M]
    (ha : Function.Injective (scalarEnd (M := R) a))
    (h : IsFiniteLength R (M ⧸ LinearMap.range (scalarEnd (M := M) a))) :
    0 ≤ Module.intersectionMultiplicity R M (Q (scalar a)) := by
  rw [intersection_formula M a ha, sub_nonneg]
  exact_mod_cast ENat.toNat_le_toNat (end_ker_length_le_coker_length (scalarEnd a))
    (Module.length_ne_top_iff.mpr h)

private theorem scalarEnd_range_eq_span :
    LinearMap.range (scalarEnd (M := R) a) = (Ideal.span ({a} : Set R) : Submodule R R) := by
  ext x
  change (∃ y : R, a*y = x) ↔ x ∈ Ideal.span ({a} : Set R)
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact dvd_mul_right a y
  · rintro ⟨y, rfl⟩
    exact ⟨y,rfl⟩

/-- The principal-quotient case of Serre's non-negativity for a nonzerodivisor in
the second argument. The hypothesis matches the finite-length tensor condition in
the definition of intersection multiplicity. -/
theorem principal_quotient_nonnegative [IsNoetherian R M]
    (ha : Function.Injective (scalarEnd (M := R) a))
    (h : IsFiniteLength R (TensorProduct R M (R ⧸ Ideal.span ({a} : Set R)))) :
    0 ≤ Module.intersectionMultiplicity R M (R ⧸ Ideal.span ({a} : Set R)) := by
  let : Mono (scalar a) := (ModuleCat.mono_iff_injective _).mpr ha
  let X := ModuleCat.of R M
  let f := scalar a
  let g := ModuleCat.ofHom (scalarEnd (M := M) a)
  let e := ρ_ X
  have hcomm : (tensorFunctor X).map f ≫ e.hom = e.hom ≫ g := scalar_tensor a
  let cokerIso := torZero X f ≪≫ cokernel.mapIso _ _ e e hcomm ≪≫
    ModuleCat.cokernelIsoRangeQuotient g
  let tensorIso : tor X (Q f) 0 ≅ X ⊗ Q f :=
    (tensorFunctor X).leftDerivedZeroIsoSelf.app (Q f)
  have hlength : IsFiniteLength R (TensorProduct R M (R ⧸ LinearMap.range (scalarEnd (M := R) a))) := by
    rwa [scalarEnd_range_eq_span]
  have hlength' : IsFiniteLength R (M ⧸ LinearMap.range (scalarEnd (M := M) a)) :=
    hlength.of_surjective (tensorIso.symm ≪≫ cokerIso).toLinearEquiv.surjective
  have hresult := principal_nonnegative M a ha hlength'
  change 0 ≤ Module.intersectionMultiplicity R M (R ⧸ LinearMap.range (scalarEnd (M := R) a)) at hresult
  rwa [scalarEnd_range_eq_span] at hresult

/-- On a finite-length first module the two Tor lengths agree. -/
theorem principal_quotient_vanishing
    (ha : Function.Injective (scalarEnd (M := R) a)) (h : IsFiniteLength R M) :
    Module.intersectionMultiplicity R M (R ⧸ Ideal.span ({a} : Set R)) = 0 := by
  have hformula := intersection_formula M a ha
  change Module.intersectionMultiplicity R M (R ⧸ LinearMap.range (scalarEnd (M := R) a)) =
    _ at hformula
  rw [scalarEnd_range_eq_span] at hformula
  rw [hformula, finiteLength_end_eq (scalarEnd a) h, sub_self]

theorem regularLocal_principal_quotient_nonnegative [IsRegularLocalRing R] [Module.Finite R M]
    (ha : Function.Injective (scalarEnd (M := R) a))
    (h : IsFiniteLength R (TensorProduct R M (R ⧸ Ideal.span ({a} : Set R)))) :
    0 ≤ Module.intersectionMultiplicity R M (R ⧸ Ideal.span ({a} : Set R)) :=
  principal_quotient_nonnegative M a ha h

end

end SerrePrincipal

#print axioms SerrePrincipal.intersection_formula
#print axioms SerrePrincipal.principal_nonnegative

#print axioms SerrePrincipal.principal_quotient_nonnegative
#print axioms SerrePrincipal.principal_quotient_vanishing
#print axioms SerrePrincipal.regularLocal_principal_quotient_nonnegative
