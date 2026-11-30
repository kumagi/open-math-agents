import EulerNonvanishing
import MergedConvergence

/-! # Nonvanishing of the rational elliptic L-series on its convergence half-plane -/

namespace WeakBSDEuler

theorem elliptic_halfplane_ne_zero (E : WeierstrassCurve ℚ) {s : ℂ}
    (hs : 3 / 2 < s.re) : E.LSeries s ≠ 0 :=
  elliptic_dirichlet_ne_zero E (BSDResearch.LSeriesSummable_of_three_halves_lt_re E hs)

theorem continuation_halfplane_ne_zero (E : WeierstrassCurve ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L) {s : ℂ}
    (hs : 3 / 2 < s.re) : L s ≠ 0 := by
  rw [hL.2 s hs]
  exact elliptic_halfplane_ne_zero E hs

theorem model_all_trivial_zeros_simple {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic]
    (M : WeakBSDRightCompletion.Model E) (n : ℕ) :
    analyticOrderAt M.L (-(n : ℂ)) = 1 :=
  all_trivial_zeros_simple M
    (fun _ hs => BSDResearch.LSeriesSummable_of_three_halves_lt_re E hs) n

#print axioms WeakBSDEuler.elliptic_halfplane_ne_zero
#print axioms WeakBSDEuler.continuation_halfplane_ne_zero
#print axioms WeakBSDEuler.model_all_trivial_zeros_simple

end WeakBSDEuler
