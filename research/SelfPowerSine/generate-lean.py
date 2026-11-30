"""Generate square-root and digit certificates using only integer arithmetic."""

import argparse
from math import isqrt
from pathlib import Path


def ceil_div(a, b):
    return -((-a)//b)


def sqrt_up(a):
    return 1+isqrt(a-1)


def generate(limit, out):
    digits = pow(limit, limit+1).bit_length() + 64
    k = (digits+31)//2
    scale = 1 << (2*digits+128)
    lo, hi = 0, 0
    steps = []
    for _ in range(k):
        lo, hi = isqrt((2*scale+lo)*scale), sqrt_up((2*scale+hi)*scale)
        steps.append((lo, hi))
    target_scale = 1 << digits
    lower_pi = isqrt((2*scale-hi)*scale)*(1 << (k+1+digits))//scale
    upper_pi = (ceil_div(sqrt_up((2*scale-lo)*scale)*(1 << (k+1+digits)), scale)
                + ceil_div(target_scale, 4**k))
    rows = []
    for n in range(2, limit+1):
        numerator = n**(n+1) * target_scale
        a, b = numerator//(2*upper_pi), numerator//(2*lower_pi)
        assert a == b and numerator < (a+1)*(2*lower_pi)
        rows.append((n, a, a % n))

    code = [
        "import PiCertificate", "",
        "/-! The kernel checks the proposed square root bounds and the π interval. -/", "",
        "namespace SelfPowerSine", "", "open Real",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 10000", "",
        f"def scale : ℕ := 2^{2*digits+128}",
        f"noncomputable def piLo : ℝ := {lower_pi}/{target_scale}",
        f"noncomputable def piHi : ℝ := {upper_pi}/{target_scale}",
        "def steps : List Interval := [",
    ]
    for i, (a, b) in enumerate(steps):
        code.append(f"  ({a}, {b})" + ("," if i+1 < len(steps) else "]"))
    code.extend([
        "", "theorem pi_interval : piLo < π ∧ π < piHi := by",
        "  have h := chain_sound (scale := scale) (x := 0) (by decide +kernel) (0,0) steps",
        "    (by simp [Encloses]) (by decide +kernel)",
        f"  have hl : steps.length = {k} := by decide +kernel",
        f"  have hf : finalInterval (0,0) steps = ({lo}, {hi}) := by decide +kernel",
        "  rw [hl, hf] at h",
        "  exact pi_bounds_of_chain h (by norm_num [scale, piLo])",
        "    (by norm_num [scale, piHi]) (by norm_num [piHi])",
        "", "end SelfPowerSine", "",
        "#print axioms SelfPowerSine.pi_interval", "",
    ])
    (out/"PiData.lean").write_text("\n".join(code))

    code = ["import PiData", "", "/-! Exact bounded digit values for the self-power sine. -/",
            "", "namespace SelfPowerSine", "", "open Real",
            "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
            "set_option exponentiation.threshold 10000", ""]
    for n, a, d in rows:
        code.extend([
            f"theorem digit_{n} : ⌊(({n}:ℕ):ℝ)^(({n}:ℕ)+1)/(2*π)⌋ % (({n}:ℕ):ℤ) = {d} := by",
            f"  refine (digit_of_pi_bounds (n := {n}) (z := {a}) pi_interval.1 pi_interval.2",
            "    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_",
            "  decide +kernel", "",
        ])
    code.extend(["end SelfPowerSine", "", f"#print axioms SelfPowerSine.digit_{limit}", ""])
    (out/"Digits.lean").write_text("\n".join(code))

    margin, witness = max((min(d, n-1-d), n) for n, _, d in rows)
    code = [
        "import Digits", "", "/-! Exact maximum of the bounded digit margin. -/", "",
        "namespace SelfPowerSine", "", "open Real", "",
        "noncomputable def margin (n : ℕ) : ℤ :=",
        "  let digit := ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ)",
        "  min digit ((n:ℤ)-1-digit)", "",
        f"theorem margin_{witness} : margin {witness} = {margin} := by",
        "  unfold margin", f"  simp only [digit_{witness}]", "  decide +kernel", "",
        "set_option maxHeartbeats 0 in",
        f"theorem margin_through_{limit} {{n : ℕ}} (hn : 2 ≤ n) (hb : n ≤ {limit}) : margin n ≤ {margin} := by",
        "  interval_cases n",
    ]
    for n, _, _ in rows:
        code.extend(["  · unfold margin", f"    simp only [digit_{n}]", "    decide +kernel"])
    code.extend([
        "", f"theorem bounded_H1 (B : ℕ) (hB : B ≤ {margin}) :",
        "    ∃ n : ℕ, 2 ≤ n ∧ (B:ℤ) ≤ margin n := by",
        f"  refine ⟨{witness}, by decide, ?_⟩",
        f"  rw [margin_{witness}]", "  exact_mod_cast hB", "",
        "end SelfPowerSine", "",
        f"#print axioms SelfPowerSine.margin_through_{limit}",
        "#print axioms SelfPowerSine.bounded_H1", "",
    ])
    (out/"Finite.lean").write_text("\n".join(code))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("limit", type=int)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    generate(a.limit, a.output)
