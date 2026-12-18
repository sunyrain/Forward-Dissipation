"""Exact checks of the residue argument and four-state seed in Fixed-Queries.tex."""
from itertools import combinations_with_replacement
from math import prod

import sympy as sp


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def gap_patterns():
    """Integer test bands. The test includes more patterns than interlacing permits."""
    cases = multiple = 0
    for n in range(1, 7):
        for r in range(5):
            N = n + r
            bands = [10*i for i in range(1, N+1)]
            # A location is an offset 2 or 5 in one of the N-1 gaps.
            choices = [10*j + u for j in range(1, N) for u in (2, 5)]
            for poles in combinations_with_replacement(choices, r):
                occupied = {}
                for h in poles:
                    occupied.setdefault(h//10, h)
                unchosen = list(poles)
                for a in occupied.values():
                    unchosen.remove(a)
                empty = [10*j + 7 for j in range(1, N) if j not in occupied]
                factors = unchosen + empty
                require(len(factors) == n+2*r-1-2*len(occupied), "degree")
                require(len(factors) <= n+2*max(r, 1)-3, "order bound")
                for t in bands:
                    derivative = prod(b-t for b in bands if b != t)
                    require(derivative*prod(a-t for a in factors+list(poles)) > 0,
                            "band residue")
                for h in occupied.values():
                    sign = prod(t-h for t in bands)*prod(a-h for a in empty)
                    sign *= prod(a-h for a in occupied.values() if a != h)
                    require(sign < 0, "gap residue")
                    for other in (h, h+1, 3*h):
                        require(-sign*(other-h)**2 >= 0, "shared pole")
                multiple += int(r > len(occupied))
                cases += 1
    print("PASS ", cases, "gap patterns including", multiple,
          "with several poles or repeated roots in one gap")


def seed():
    x, v, z = sp.symbols("x v z")
    g = [sum((-v)**i * sp.binomial(3, i) * sp.binomial(j-i+2, 2)
             for i in range(min(j, 3)+1)) for j in range(8)]
    h = [sum(g[i] * x**(j-i) for i in range(j+1)) for j in range(8)]
    v0 = sp.Rational(6, 5)
    require(sp.expand(h[7]-x*h[6]+3*(v-2)*(v-1)*(5*v-6)) == 0, "g7")
    require(g[7].subs(v, v0) == 0 and sp.diff(g[7], v).subs(v, v0) == sp.Rational(12, 5),
            "transverse v derivative")
    shifted = sp.Poly(125*h[6].subs({x: z+v0, v: v0}), z)
    require(shifted.all_coeffs() == [125, 825, 2190, 2906, 1875, 375, -100], "h6")
    require(shifted.eval(sp.Rational(14, 100)) < 0 < shifted.eval(sp.Rational(15, 100)),
            "root bracket")
    require(shifted.count_roots(0, sp.oo) == 1, "positive root count")
    print("PASS  shifted degree-six seed, strict bracket and two transverse directions")


def physical():
    s, q = sp.symbols("s q")

    def ring(forward, launch, back):
        a, b, c = forward
        # Reverse rates all one. Preserve the two winding coefficients.
        tilted = sp.Matrix([[s+a+1+launch, -a, -1/q, -launch],
                            [-1, s+b+1, -b, 0], [-c*q, -1, s+c+1, 0],
                            [-back, 0, 0, s+back]])
        U, rho = a*b*c, sp.Rational(1, a*b*c)
        D = 1+s/back
        R = sp.cancel(tilted.det()/(U*(s+back)) + q + rho/q)
        require(q not in R.free_symbols and R.subs(s, 0) == 1+rho, "tilted determinant")
        return sp.cancel(R*D), D, R, rho

    P, D, R, rho = ring((2, 4, 8), 2, sp.Integer(1))
    _, D2, R2, rho2 = ring((3, 6, 8), 3, sp.Rational(2, 3))
    require(rho > rho2, "cost ordering")
    for y in (-2*sp.sqrt(rho), 2*sp.sqrt(rho)):
        # Affine dependence on y and four sign changes force one root in each interval.
        for i, t in enumerate((0, 1, 4, 8, 20)):
            require((-1)**i * (P-y*D).subs(s, -t) > 0, "common band brackets")
    S = (s+4)*(s+8)
    Z = sp.expand(S*D2**2)
    require(sp.cancel((s+1)*Z*R).subs(s, -1) < 0, "negative residue")
    require(sp.degree(sp.cancel(Z*R2), s) == 7, "other polynomial")
    # Compute the branch with constant term one from rho*D*phi^2 - P*phi + D.
    phi = sp.Integer(1)
    for j in range(1, 9):
        e = sp.expand(rho*D*phi**2-P*phi+D).coeff(s, j)
        phi += e/(1-rho)*s**j
    require(all(sp.expand(rho*D*phi**2-P*phi+D).coeff(s, j) == 0 for j in range(9)),
            "quadratic to order eight")
    continuous = sp.expand(Z*phi).coeff(s, 8)
    atomic = sp.series(sp.cancel(Z*(R2-R)), s, 0, 9).coeff(s, 8)
    require(continuous > 0 and atomic > 0, "two signs at an eightfold confluent list")
    print("PASS  two physical four-state determinants, four bands and eighth coefficients")
    print("       continuous", continuous, "atomic", atomic)


if __name__ == "__main__":
    gap_patterns()
    seed()
    physical()
    print("Finite tests only. The two implicit function arguments require review.")
