"""Check an additive-group obstruction on two fibers of the conic surface."""

from functools import cache

from sympy import Poly, expand, factor, gcd, resultant, symbols


def main():
    t, u, v, b = symbols("t u v b")
    s, r = u+v, 1-u*v
    den = (1+u*u)*(1+v*v)
    f = (-s*(1-t*t)+2*b*r*t)*den - (b-1)*s*(1-(u*v)**2)*(1+t*t)
    results = []

    for u0, v0 in [(0, 1), (0, 2)]:
        @cache
        def jet(*args):
            return expand(f.diff(*args).subs({u: u0, v: v0})) if args else expand(f.subs({u:u0, v:v0}))

        T, U, V = jet(t), jet(u), jet(v)
        H = -jet(u,v)*T**2 + (jet(u,t)*V+jet(v,t)*U)*T - jet(t,t)*U*V

        def log_numer(z, value):
            A = T*jet(z,u)-U*jet(z,t)
            B = T*jet(z,v)-V*jet(z,t)
            C = (T**3*jet(z,u,v)-T**2*(V*jet(z,u,t)+U*jet(z,v,t))
                 + T*U*V*jet(z,t,t)+jet(z,t)*H)
            return value*C - T*A*B

        N = expand(log_numer(u, U)*V**2 - log_numer(v, V)*U**2)
        base = jet()
        print(f"fiber {(u0,v0)} base={factor(base)}", flush=True)
        hits = [resultant(base, test, t) for test in (N, T, U, V)]
        print(*(str(factor(h)) for h in hits), sep="\n", flush=True)
        pol = hits[0]*hits[1]*hits[2]*hits[3]
        results.append(pol)

    common = Poly(gcd(*results), b).monic().as_expr()
    assert common == expand(b**4*(b-1)**2)
    print(f"monic gcd={factor(common)}")


if __name__ == "__main__":
    main()
