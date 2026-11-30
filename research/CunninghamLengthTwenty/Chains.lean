import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import PrimeData
import Prefix

/-! Exact certificates for John Armitage’s two length-20 Cunningham chains. -/

namespace CunninghamCertificates

open CunninghamChain

private theorem composite_of_factor {n d : ℕ} (h1 : 1 < d) (h2 : d < n)
    (hd : d ∣ n) : ¬n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

theorem length20First : IsFirstKindChainOfLength 75949683268775452969189499 20 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact prime_75949683268775452969189499
    · exact prime_151899366537550905938378999
    · exact prime_303798733075101811876757999
    · exact prime_607597466150203623753515999
    · exact prime_1215194932300407247507031999
    · exact prime_2430389864600814495014063999
    · exact prime_4860779729201628990028127999
    · exact prime_9721559458403257980056255999
    · exact prime_19443118916806515960112511999
    · exact prime_38886237833613031920225023999
    · exact prime_77772475667226063840450047999
    · exact prime_155544951334452127680900095999
    · exact prime_311089902668904255361800191999
    · exact prime_622179805337808510723600383999
    · exact prime_1244359610675617021447200767999
    · exact prime_2488719221351234042894401535999
    · exact prime_4977438442702468085788803071999
    · exact prime_9954876885404936171577606143999
    · exact prime_19909753770809872343155212287999
    · exact prime_39819507541619744686310424575999
  · change ¬Nat.Prime 79639015083239489372620849151999
    exact composite_of_factor (d := 5164009)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem noPrimePredecessorFirst (p : ℕ) (h : 2*p + 1 = 75949683268775452969189499) :
    ¬p.Prime := by
  obtain rfl : p = 37974841634387726484594749 := by omega
  exact composite_of_factor (d := 59)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem length20Second : IsSecondKindChainOfLength 3352894966466100254851081 20 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact prime_3352894966466100254851081
    · exact prime_6705789932932200509702161
    · exact prime_13411579865864401019404321
    · exact prime_26823159731728802038808641
    · exact prime_53646319463457604077617281
    · exact prime_107292638926915208155234561
    · exact prime_214585277853830416310469121
    · exact prime_429170555707660832620938241
    · exact prime_858341111415321665241876481
    · exact prime_1716682222830643330483752961
    · exact prime_3433364445661286660967505921
    · exact prime_6866728891322573321935011841
    · exact prime_13733457782645146643870023681
    · exact prime_27466915565290293287740047361
    · exact prime_54933831130580586575480094721
    · exact prime_109867662261161173150960189441
    · exact prime_219735324522322346301920378881
    · exact prime_439470649044644692603840757761
    · exact prime_878941298089289385207681515521
    · exact prime_1757882596178578770415363031041
  · change ¬Nat.Prime 3515765192357157540830726062081
    exact composite_of_factor (d := 1158827)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem noPrimePredecessorSecond (p : ℕ) (h : 2*p - 1 = 3352894966466100254851081) :
    ¬p.Prime := by
  obtain rfl : p = 1676447483233050127425541 := by omega
  exact composite_of_factor (d := 1699)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


private theorem second_shift (p i j : ℕ) :
    secondKindTerm (secondKindTerm p i) j = secondKindTerm p (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    change 2 * secondKindTerm (secondKindTerm p i) j - 1 = 2 * secondKindTerm p (i+j) - 1
    rw [ih]

theorem exactLengthsThrough20First (k : ℕ) (hk : 0 < k) (hb : k ≤ 20) :
    ∃ p, IsFirstKindChainOfLength p k :=
  ⟨_, CunninghamFirstKind.exact_suffix length20First hk hb⟩

theorem exactLengthsThrough20Second (k : ℕ) (hk : 0 < k) (hb : k ≤ 20) :
    ∃ p, IsSecondKindChainOfLength p k := by
  refine ⟨secondKindTerm 3352894966466100254851081 (20-k), hk, fun i hi => ?_, ?_⟩
  · rw [second_shift]
    exact length20Second.2.1 _ (by omega)
  · rw [second_shift, Nat.sub_add_cancel hb]
    exact length20Second.2.2

end CunninghamCertificates

#print axioms CunninghamCertificates.length20First
#print axioms CunninghamCertificates.length20Second
#print axioms CunninghamCertificates.noPrimePredecessorFirst
#print axioms CunninghamCertificates.noPrimePredecessorSecond
#print axioms CunninghamCertificates.exactLengthsThrough20First
#print axioms CunninghamCertificates.exactLengthsThrough20Second
