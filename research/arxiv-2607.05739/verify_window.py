#!/usr/bin/env python3
"""Check every phase window through 10**digits using only integer arithmetic."""
import argparse
import json
from pathlib import Path


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def certificate(path, integer):
    data = json.loads(path.read_text())
    bits = int(data["bits"])
    if bits < 2:
        raise ValueError("Invalid scale")
    scale = integer(1) << bits
    start_lo, start_hi = (integer(int(data["start"][key], 16)) for key in ("lower", "upper"))
    ratio_lo, ratio_hi = (integer(int(data["multiplier"][key], 16)) for key in ("lower", "upper"))
    if not 0 < start_lo <= start_hi < scale:
        raise ValueError("The start interval must lie in (0, 1)")
    if not scale < ratio_lo <= ratio_hi:
        raise ValueError("The multiplier interval must lie in (1, infinity)")
    return bits, start_lo, start_hi, ratio_lo, ratio_hi


def misses_window(lo, hi, scale, n):
    # The window is n+1/2+1/(8n) < t < n+1/2+1/(3n).
    half = (2 * n + 1) * (scale >> 1)
    if hi <= half:
        return True
    if (lo - half) * (3 * n) >= scale:
        return True
    return (hi - half) * (8 * n) <= scale


def verify(path, digits, integer):
    bits, lo, hi, ratio_lo, ratio_hi = certificate(path, integer)
    scale = integer(1) << bits
    end = integer(10)**digits
    stop = (end + 1) << bits
    checked_indices = 0
    tested_windows = 0
    while lo < stop:
        if hi - lo >= scale:
            raise ValueError(f"Phase {checked_indices} needs narrower enclosures")
        first = max(64, lo >> bits)
        last = min(end, hi >> bits)
        for n in range(int(first), int(last) + 1):
            tested_windows += 1
            if not misses_window(lo, hi, scale, n):
                raise ValueError(f"Phase {checked_indices} intersects a necessary window")
        lo = (lo * ratio_lo) >> bits
        hi = ceil_div(hi * ratio_hi, scale)
        checked_indices += 1
    print(f"max_n\t10^{digits}")
    print(f"fixed_point_bits\t{bits}")
    print(f"checked_phase_indices\t{checked_indices}")
    print(f"tested_windows\t{tested_windows}")
    print(f"first_phase_above_bound\t{checked_indices}")
    print("unexcluded_windows\t0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("digits", type=int)
    parser.add_argument("--flint-integers", action="store_true")
    args = parser.parse_args()
    if args.digits < 2:
        parser.error("Use at least two decimal powers")
    if args.flint_integers:
        from flint import fmpz
        verify(args.certificate, args.digits, fmpz)
    else:
        verify(args.certificate, args.digits, int)


if __name__ == "__main__":
    main()
