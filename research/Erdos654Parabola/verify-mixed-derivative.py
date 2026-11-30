"""Evaluate the real parabola collision surface obstruction in exact rationals."""

from fractions import Fraction


def main():
    t, u, v = 3, -2, 4
    s = u + v
    k = u*u + v*v + 1 - 2*t*t
    assert s*k - 2*t == 0

    ft, fu, fv = -4*t*s - 2, k + 2*u*s, k + 2*v*s
    fuu, fuv, fvv = 4*u + 2*s, 2*s, 4*v + 2*s
    fut = fvt = -4*t
    ftt = -4*s
    hu, hv = -Fraction(fu, ft), -Fraction(fv, ft)
    huv = -(fuv + fut*hv + fvt*hu + ftt*hu*hv)/ft

    pu, pv = fuu + fut*hu, fuv + fut*hv
    qu, qv = fuv + fvt*hu, fvv + fvt*hv
    puv = 2 - 4*hu*hv + fut*huv
    quv = 2 - 4*hu*hv + fvt*huv
    mixed = puv/fu - pu*pv/fu**2 - quv/fv + qu*qv/fv**2

    assert mixed == Fraction(-18436152, 19827925)
    print(f"F_t={ft} F_u={fu} F_v={fv}")
    print(f"h_u={hu} h_v={hv} h_uv={huv}")
    print(f"mixed derivative={mixed}")


if __name__ == "__main__":
    main()
