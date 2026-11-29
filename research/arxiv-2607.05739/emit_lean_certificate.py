#!/usr/bin/env python3
"""Append a kernel-checkable exact certificate to Window.lean."""
import argparse
import json
from pathlib import Path

TAIL = """
namespace ArctanWindow

private def certificateScale : ℕ := 2^{bits}
private def certificateBound : ℕ := 10^{digits}
private def startLower : ℕ := {start_lo}
private def startUpper : ℕ := {start_hi}
private def ratioLower : ℕ := {ratio_lo}
private def ratioUpper : ℕ := {ratio_hi}

set_option maxRecDepth 150000 in
set_option maxHeartbeats 30000000 in
theorem numeric_certificate :
    check certificateScale certificateBound ratioLower ratioUpper {phases}
      startLower startUpper = true := by
  decide +kernel

/-- The finite conclusion, conditional on the real enclosures supplied by Arb. -/
theorem no_integer_in_range
    (hstart : (startLower : ℝ) ≤ certificateScale * Real.exp (-phaseConstant) ∧
      (certificateScale : ℝ) * Real.exp (-phaseConstant) ≤ startUpper)
    (hratio : (ratioLower : ℝ) ≤ certificateScale * Real.exp (Real.pi/2) ∧
      (certificateScale : ℝ) * Real.exp (Real.pi/2) ≤ ratioUpper) :
    ∀ n : ℕ, 5 ≤ n → n ≤ 10^{digits} → ¬ Arxiv.«2607.05739».IsIntegerValue n := by
  exact no_integer_of_checked
    (by decide +kernel : 0 < certificateScale)
    (by decide +kernel : startUpper < certificateScale)
    hstart.1 hstart.2 hratio.1 hratio.2 numeric_certificate

end ArctanWindow

#print axioms ArctanWindow.numeric_certificate
#print axioms ArctanWindow.no_integer_in_range
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("constants", type=Path)
    parser.add_argument("digits", type=int)
    parser.add_argument("phases", type=int)
    args = parser.parse_args()
    if args.digits < 2 or args.phases < 1:
        parser.error("Both the bound exponent and phase count must be positive")
    data = json.loads(args.constants.read_text())
    values = {"bits": int(data["bits"]), "digits": args.digits, "phases": args.phases}
    for name, category, side in (
        ("start_lo", "start", "lower"), ("start_hi", "start", "upper"),
        ("ratio_lo", "multiplier", "lower"), ("ratio_hi", "multiplier", "upper"),
    ):
        values[name] = hex(int(data[category][side], 16))
        if values[name].startswith("-"):
            raise ValueError("Negative certificate endpoint")
    base = Path(__file__).with_name("Window.lean")
    print(base.read_text())
    print(TAIL.format(**values))


if __name__ == "__main__":
    main()
