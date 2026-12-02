import DyadicOrder
import StrongPNTBridge

/-! Full irrationality proof for the explicit dyadic step function. -/
namespace Erdos270Jumps

theorem dyadic_series_irrational : Irrational (Erdos270.series dyadicOrder) :=
  dyadic_irrational_of_pnt verified_psi_upper

#print axioms dyadic_series_irrational
end Erdos270Jumps
