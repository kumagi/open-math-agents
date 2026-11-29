#!/usr/bin/env python3
"""Enclose the two phase constants by integer multiples of 2**(-bits)."""
import argparse
import json
import flint
from flint import acb, arb, ctx


def integer_endpoint(bound):
    integer = bound.unique_fmpz()
    if integer is None or not bound.is_exact():
        raise ValueError("Expected an exact integer endpoint")
    return int(integer)


def enclose(value, scale):
    scaled = value * scale
    lower = integer_endpoint(scaled.lower().floor())
    upper = integer_endpoint(scaled.upper().ceil())
    if lower >= upper:
        raise ValueError("Invalid interval enclosure")
    return {"lower": hex(lower), "upper": hex(upper)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=int)
    args = parser.parse_args()
    if args.bits < 256:
        parser.error("Use at least 256 bits")
    ctx.prec = args.bits + 128
    z = acb(1, 1)
    phase = z.lgamma().imag
    principal_phase = z.gamma().arg()
    if not (-arb.pi() < phase < 0 and phase.overlaps(principal_phase)):
        raise ValueError("Could not confirm the expected log-gamma branch")
    start = phase.exp()
    multiplier = (arb.pi() / 2).exp()
    scale = 1 << args.bits
    print(json.dumps({
        "bits": args.bits,
        "python_flint": flint.__version__,
        "start": enclose(start, scale),
        "multiplier": enclose(multiplier, scale),
    }, indent=2))


if __name__ == "__main__":
    main()
