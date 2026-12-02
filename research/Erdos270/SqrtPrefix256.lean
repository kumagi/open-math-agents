import FareyPrefix

/-! Verified Farey denominator bound for every monotone continuation of
the specified finite prefix. Regenerate with generate-brackets.py. -/
namespace Erdos270Modular
open Finset Plateau270
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def testOrder : ℕ → ℕ := Nat.sqrt

private theorem checkedD : denominator testOrder 256 = 1719026679765602425163075224012847568483360626361538463481350781531776993547128856639262649074831090724072194828060486362857472000000 := by decide +kernel

private theorem checkedA : numerator testOrder 256 = 2039256427371975734825883958911454937252488988638871931304828294525547697334115799082124392392371354628309942974772587072690801598720 := by
  unfold numerator
  rw [checkedD]
  decide +kernel

private theorem checkedT : nextDen testOrder 256 = 33412837312618647919075492671098880000 := by decide +kernel

theorem SqrtPrefix256 (f : ℕ → ℕ) (hf : Monotone f)
    (hp : ∀ j, 1 ≤ j → j ≤ 257 → f j=(Nat.sqrt) j)
    {q : ℕ} {z : ℤ} (hq : 0<q) (hz : (q:ℝ)*Erdos270.series f=z) :
    9154358448658350187 ≤ q := by
  obtain ⟨hD,hA,hT⟩ := prefix_congr (n:=256) (g:=testOrder) hp (by decide)
  rw [checkedD] at hD
  rw [checkedA] at hA
  rw [checkedT] at hT
  have ho : 2 ≤ f (256+1) := by rw [hp _ (by decide) (by decide)]; decide +kernel
  exact denominator_of_bracket (n:=256) (a:=2814360505443042333) (b:=2372414145860978188) (c:=8045322200260497211) (d:=6781944302797371999) hf ho
    (by decide) (by decide +kernel)
    (by rw [hD,hA]; decide +kernel) (by rw [hD,hA,hT]; decide +kernel) hq hz

#print axioms SqrtPrefix256
end Erdos270Modular
