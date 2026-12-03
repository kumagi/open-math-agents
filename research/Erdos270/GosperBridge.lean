import JumpBound

/-! A rational antidifference for a four-shift linear relation. -/
namespace Erdos270Gosper

def rho (k : ℚ) := 2*(2*k+1)/(3*(3*k+2)*(3*k+4))
def cert (k : ℚ) := (270*k^2+243*k+87)/(3*k+2)

theorem four_shift (k : ℚ) (hk : 0 ≤ k) :
    18*(5*k+2)-17*(5*k+3)/(3*k+2)+30*(5*k+4)/((3*k+2)*(3*k+3))+
    60*(5*k+6)/((3*k+2)*(3*k+3)*(3*k+4)*(3*k+5)) =
    cert k-rho k*cert (k+1) := by
  unfold cert rho
  have h2 : 3*k+2 ≠ 0 := by linarith
  have h3 : 3*k+3 ≠ 0 := by linarith
  have h4 : 3*k+4 ≠ 0 := by linarith
  have h5 : 3*k+5 ≠ 0 := by linarith
  rw [show 3*(k+1)+2=3*k+5 by ring]
  field_simp
  ring

theorem endpoint : cert 0-(18-17+30/2+60/24)=25 := by norm_num [cert]

#print axioms four_shift
#print axioms endpoint
end Erdos270Gosper
