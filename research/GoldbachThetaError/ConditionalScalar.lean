import Reduction
import OddTotients
import FiniteAll

/-! The complete scalar error from the numerical large-argument PNT estimate. -/
namespace GoldbachThetaError

/-- The explicit BKLNW estimate for large n suffices for the complete scalar
recentering error in the Goldbach reduction. The finite range and odd moduli
have no extra assumptions. -/
theorem scalar_of_explicit_theta
    (h : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H2) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 :=
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.main
    (fun n hn hb _ => GoldbachPrimeBlocks.checked_finite n hn hb) h
    GoldbachOddTotients.sum_odd_inverse_totients

#print axioms scalar_of_explicit_theta
end GoldbachThetaError
