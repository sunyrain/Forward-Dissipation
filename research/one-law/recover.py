"""Reconstruct parameters from scalar Taylor coefficients only.

The two input files contain no rates, state traces, eigenvectors or second-gap
data. The proof of the bidegree bound and case distinctions is in the note.
This program treats the two quartic examples in its worked example section.
"""
from pathlib import Path
import sympy as S

HERE = Path(__file__).resolve().parent
s, y, t = S.symbols("s y t")


def series_matrix(coeff):
    assert len(coeff) == 32 and coeff[0] == 1
    powers = [[S.Integer(1)] + [S.Integer(0)]*31]
    for _ in range(4):
        powers.append([sum(coeff[i]*powers[-1][n-i] for i in range(n+1))
                       for n in range(32)])
    cols = [(i, j) for j in range(5) for i in range(7)]
    rows = [[powers[j][n-i] if n >= i else S.Integer(0) for i, j in cols]
            for n in range(32)]
    # Two linear constraints shared by the bidegree-(6,4) annihilators.
    rows.append([j if i == 0 else 0 for i,j in cols])  # F_y(0,1)
    rows.append([int(i == 6 and j == 0) for i,j in cols])  # F at (infinity,0)
    return S.Matrix(rows), cols


def relation(coeff):
    M, cols = series_matrix(coeff)
    # Solve a small rational interpolation problem. Each polynomial is
    # normalized to primitive integer coefficients, positive at s^6 y^4.
    rows = []
    for row in M.tolist():
        denominator = S.ilcm(*(a.q for a in row))
        rows.append([int(v*denominator) for v in row])
    K = S.polys.matrices.DomainMatrix.from_list_sympy(34, 35, rows).to_field()
    ker = K.nullspace().to_Matrix()
    assert ker.rows == 1 and M*ker.T == S.zeros(34, 1)
    expr = sum(z*s**i*y**j for z, (i, j) in zip(list(ker), cols))
    f = S.Poly(expr, s, y).clear_denoms(convert=True)[1].primitive()[1]
    if f.LC() < 0:
        f = -f
    assert f.degree_list() == (6, 4)
    return f.as_expr()


def rational_pairing(f):
    # If u,v,w,x are the four roots, the three roots of the cubic
    # are uv+wx, uw+vx and ux+vw. The rational root is the complementary pairing.
    a4, a3, a2, a1, a0 = S.Poly(f, y).all_coeffs()
    b, c, d, e = [S.cancel(g/a4) for g in (a3, a2, a1, a0)]
    cubic = t**3 - c*t**2 + (b*d-4*e)*t + 4*c*e-b*b*e-d*d
    fac = S.factor_list(S.cancel(cubic).as_numer_denom()[0], t)[1]
    assert sorted((S.degree(g, t), k) for g, k in fac) == [(1, 1), (2, 1)]
    line, = [S.Poly(g, t) for g, k in fac if S.degree(g, t) == 1]
    quad, = [g for g, k in fac if S.degree(g, t) == 2]
    # Exclude a split over C(s), not just over Q(s).
    disc = S.factor_list(S.discriminant(quad, t), s)[1]
    assert any(k % 2 and S.degree(g, s) for g, k in disc)
    H = S.cancel(-line.nth(0)/line.nth(1))
    # Pair products are exchanged, so no individual root can be fixed.
    # A 2+2 orbit split would fix another pairing. Thus all four are conjugate.
    delta = S.cancel(H**2 - 4*e)
    assert any(k % 2 and S.degree(g,s)
               for term in delta.as_numer_denom() for g,k in S.factor_list(term,s)[1])
    assert S.Poly(f,y).primitive()[0] == 1
    return -b, c, d, H


def value(f, x):
    if x == S.oo:
        g = S.Poly(f, s).LC()
    else:
        g = f.subs(s, x)
    roots = S.roots(g, y)
    assert sum(roots.values()) == 4 and all(r.is_Rational for r in roots)
    return roots


def solve(coeff, verbose=True):
    f = relation(coeff)
    total, e2, d, H = rational_pairing(f)
    end, start = value(f, S.oo), value(f, 0)
    assert len(end) == 4 and 0 in end and start[1] == 2
    # Pair the physical limit 0 with its unique complement.
    h = S.limit(H, s, S.oo)
    choices = [z for z in end if z and S.prod(v for v in end if v not in (0, z)) == h]
    other, = choices
    eta = S.cancel(other/(other-1))
    # Conditional on the physical germ b, its complement z obeys
    # (b+z)(total-b-z) = e2-H and b*z*(total-b-z)+(H-b*z)*(b+z) = -d.
    # The observed derivative picks the correct pairing at zero.
    assert H.subs(s,0) != 1+S.prod(z**n for z,n in start.items())
    vals = [r for r in start if r != 1]
    if len(vals) == 1:
        returned = vals[0]
    else:
        assert len(vals) == 2
        def at0(r):
            return r.subs(s, 0)
        def prime(r):
            return S.diff(r, s).subs(s, 0)
        passed = []
        for z in vals:
            p = 1+z
            q = at0(total)-p
            assert p != q and p*q == at0(e2-H)
            dp = (prime(e2-H)-p*prime(total))/(q-p)
            dq = prime(total)-dp
            dz = dp-coeff[1]
            du = z*coeff[1]+dz
            if du*q+z*dq+(prime(H)-du)*p+(at0(H)-z)*dp == -prime(d):
                passed.append(z)
        companion, = passed
        returned, = [z for z in vals if z != companion]
    v = S.cancel(1/(1-eta+eta/returned))
    assert 0 < eta < 1 and v > 1
    if verbose:
        print("At infinity", end, "pair invariant", h)
        print("At zero", start, "edge return", returned)
        print("Trace mean at infinity", S.limit(total, s, S.oo)/4)
        print("Recovered retention", eta, "and exp(affinity)", v)
    return eta, v, f


def read(name):
    # Orders 32 through 48 are held out, including during interpolation.
    with (HERE/name).open(encoding="ascii") as f:
        return [S.Rational(next(f).strip()) for _ in range(32)]


if __name__ == "__main__":
    for label in ("aligned", "directed"):
        print(label)
        solve(read(label+".txt"))
