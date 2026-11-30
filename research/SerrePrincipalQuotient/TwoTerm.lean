import FormalConjecturesForMathlib.RingTheory.IntersectionMultiplicity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import EndLength

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex
open scoped ZeroObject

namespace SerrePrincipal

universe u
set_option maxHeartbeats 1000000
variable {R : Type u} [CommRing R]

noncomputable section

variable {A B : ModuleCat.{u} R}

def twoTerm (f : A ⟶ B) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.mk B A 0 f 0 (by simp) (fun _ => ⟨0, 0, by simp⟩)

theorem twoTermX_zero (f : A ⟶ B) (n : ℕ) :
    IsZero ((twoTerm f).X (n+2)) := by
  cases n with
  | zero => exact Limits.isZero_zero (ModuleCat.{u} R)
  | succ n =>
    let e := ChainComplex.mkXIso B A 0 f 0 (by simp)
      (fun _ => ⟨0, 0, by simp⟩) n
    exact (Limits.isZero_zero (ModuleCat.{u} R)).of_iso e

@[simp] theorem twoTerm_d (f : A ⟶ B) : (twoTerm f).d 1 0 = f :=
  ChainComplex.mk_d_1_0 ..

@[simp] theorem twoTerm_d2 (f : A ⟶ B) : (twoTerm f).d 2 1 = 0 :=
  ChainComplex.mk_d_2_1 ..

abbrev Q (f : A ⟶ B) := ModuleCat.of R (B ⧸ LinearMap.range f.hom)

def augmentation (f : A ⟶ B) : twoTerm f ⟶ (ChainComplex.single₀ _).obj (Q f) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (LinearMap.range f.hom).mkQ, by
      rw [twoTerm_d]
      exact ModuleCat.hom_ext (LinearMap.range_mkQ_comp _)⟩

private theorem augmentation_zero (f : A ⟶ B) :
    (augmentation f).f 0 = ModuleCat.ofHom (LinearMap.range f.hom).mkQ := by
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem augmentation_quasiIso (f : A ⟶ B) [Mono f] :
    QuasiIso (augmentation f) where
  quasiIsoAt n := by
    rcases n with _ | _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change ((twoTerm f).d 1 0).hom.range = LinearMap.ker ((augmentation f).f 0).hom
        rw [augmentation_zero, twoTerm_d]
        exact (Submodule.ker_mkQ _).symm
      · rw [ModuleCat.epi_iff_surjective]
        change Function.Surjective ((augmentation f).f 0).hom
        rw [augmentation_zero]
        exact Submodule.mkQ_surjective _
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      rw [(twoTerm f).exactAt_iff' 2 1 0 (by simp) (by simp)]
      apply (ShortComplex.exact_iff_mono _ (twoTerm_d2 f)).2
      change Mono ((twoTerm f).d 1 0)
      rw [twoTerm_d]
      infer_instance
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact ShortComplex.exact_of_isZero_X₂ _ (twoTermX_zero f n)

def resolution (f : A ⟶ B) [Mono f] [Projective A] [Projective B] :
    ProjectiveResolution (Q f) where
  complex := twoTerm f
  projective n := by
    rcases n with _ | _ | n
    · exact ‹Projective B›
    · exact ‹Projective A›
    · exact (twoTermX_zero f n).projective
  π := augmentation f
  quasiIso := augmentation_quasiIso f

end

end SerrePrincipal

#print axioms SerrePrincipal.resolution
