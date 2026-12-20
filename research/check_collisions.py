"""Exact finite checks for Multiple-Collisions.tex. No fitted rates or float tolerances."""

from math import prod

import sympy as sp


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def plan(m, d):
    a = (m-1)//2
    penalty = int(m % 2 == 1 and (d-a) % 2 == 1)
    b = min(2*d, d+a-penalty)
    L = min(m+d, 3*d+1)
    u = L-b-1
    # Two roots near zero exactly in the case of a linear factor x-w.
    initial = 1+(d-u) % 2
    s = u+1-initial
    excess = initial+2*s-(L-d)
    require(s >= 1 and 0 <= excess <= 2 and (d-s) % 2 == 0, m, d)
    require(initial == 1 or (m == 2*u and excess == 0), m, d, "second root")
    return b, L, initial, d-s, excess


def counter(word, m):
    height = 0
    for entry in word:
        height += 1 if entry == "x" else -1
        require(0 <= height <= m, m, word)
    require(height == m, m, word)


def patterns():
    total = 0
    for m in range(3, 67):
        for d in range(1, 65):
            b, L, initial, r, excess = plan(m, d)
            # Check either position of the perturbed middle root in each
            # triple. Heights at the ends of groups do not depend on this choice.
            for group in ("xxvx", "xvxx"):
                final = (group, "xvx", "vx")[excess]
                word = ("x"*(m+d-L+initial) + "xvvx"*(r//2)
                        + group*(d-r-1) + final)
                require(word.count("x") == m+d and word.count("v") == d, word)
                counter(word, m)
            # Independent upper optimization from the two Rolle inequalities.
            N = m+d
            feasible = [q for q in range(N)
                        if q <= 2*d and
                        (N < d+2*(N-q-1)+1 or
                         (N == d+2*(N-q-1)+1 and (d+N-q-1) % 2 == 0))]
            require(max(feasible) == b, m, d, feasible)
            k = m+2*d
            require(k+3 <= k+b+1 <= min(2*k-2, m+6*d+1), m, d, b)
            total += 1
    print("PASS ", total, "ring sizes, counter orders and upper optimization")


def placements():
    """Check the two alternating lists, spare singletons and new gap count."""
    cases = sharp = 0
    for m in range(3, 35):
        for d in range(1, 33):
            b, L, _, r, _ = plan(m, d)
            require(r//2 == max(0, (b+2-m)//2), m, d, L, r)
            for j in range(d+1):
                cases += 1
                q = min(b, m+2*j-1)
                if m > 2*(d-2*j)+1:
                    require(r//2 <= j and q == b, m, d, j, "two-site realization")
                    continue
                sharp += 1
                s = d-2*j
                # The first x is on site 1. Each pair adds x v v x to
                # the merged word. Each triple contributes its rightmost x.
                lists = ["x"+"vx"*j, "xv"*j]
                for i in range(s):
                    for l in (2*i, 2*i+1):
                        if l == 0:
                            lists[1] += "x"
                        elif l < m-1:
                            lists.append("x")
                    lists[0] += "vx"
                require(len(lists) == m, m, d, j, "ring size")
                require(all(w == "x"+"vx"*w.count("v") for w in lists), lists)
                require([w.count("v") for w in lists[:2]] == [d-j, j], m, d, j)
                require(q == m+d-s-1 and m+2*d+q+1 == 2*m+2*d+2*j, m, d, j)
            for h in range(1, m+1):
                g = (d+h-1)//h
                upper = 2*m+4*d-2*g
                lower = m+2*d+1+(b if h > 1 else min(2*d, m-1))
                require(lower <= upper, m, d, h)
                if (h == 1 and m <= 2*d+1) or (h == 2 and m == 3 and d % 2):
                    require(lower == upper, m, d, h, "sharp families")
    print("PASS ", cases, "placement budgets including", sharp, "sharp constructions")


def witnesses():
    """Sign brackets and square freeness certify distinct simple positive roots."""
    X = sp.Symbol("X")
    cases = ((3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3),
             (5, 2), (5, 3), (5, 4), (6, 4), (7, 3), (9, 2), (10, 6))
    roots = 0
    for m, d in cases:
        q, L, initial, r, excess = plan(m, d)
        v = tuple(map(sp.Integer, range(1, d+1)))
        e, radius = sp.Rational(1, 2**128), sp.Rational(1, 4)
        P = prod(X-i for i in v)
        U = prod(X-i for i in v[r:])
        F = X**(m+L-d)*P**3
        Y = e*U*(X-e)**(initial-1) + e**4
        G = sp.Poly(F-Y, X)
        require(sp.degree(Y, X) == L-q-1 and G.is_sqf, m, d, "degree or gcd")

        def change(a, b):
            return G.eval(a)*G.eval(b) < 0

        def bracket(a, b):
            require(a < b and change(a, b), m, d, a, b)
            return (a, b)

        selected = ([bracket(0, radius)] if initial == 1 else
                    [bracket(0, 2*e), bracket(2*e, radius)])
        for i in v[:r]:
            selected.append(bracket(i-radius, i) if i % 2 else bracket(i, i+radius))
        for i in v[r:]:
            left = bracket(i-radius, i-e)
            right = bracket(i+e, i+radius)
            mid = bracket(i-e, i) if change(i-e, i) else bracket(i, i+e)
            group = ([left, mid, right], [left, right], [right])
            selected.extend(group[excess if i == d else 0])
        require(len(selected) == L and all(G.eval(i) != 0 for i in v), m, d)
        require(all(b <= c for (_, b), (c, _) in zip(selected, selected[1:])), m, d)
        require(all(not a < i < b for a, b in selected for i in v), m, d)
        order = [((a+b)/2, "x") for a, b in selected] + [(i, "v") for i in v]
        word = "".join(event for _, event in sorted(order))
        counter(word, L-d)
        if m >= 2*d+1:
            require("vv" not in word and word[0] == word[-1] == "x", m, d)
        roots += L
    print("PASS ", len(cases), "rational polynomials and", roots, "simple root brackets")


def coefficients():
    """Compare (3) with long division, also with zero padding."""
    X = sp.Symbol("X")
    checks = 0
    for m, d in [(3, 2), (4, 3), (7, 3), (11, 2), (5, 6)]:
        q, L, *_ = plan(m, d)
        k = m+2*d
        v = list(range(2, 2*d+1, 2))
        x = list(map(sp.Integer, range(1, 2*L, 2)))
        D = sp.Poly(prod((1-i*X)**3 for i in v), X)
        B = sp.Poly(prod(1-i*X for i in x), X)
        h = []
        for n in range(k+q+1):
            h.append(D.nth(n)-sum(B.nth(i)*h[n-i] for i in range(1, min(n, L)+1)))
        for j in range(q):
            moment = sum(t**(k+L-3*d+j)*prod((t-i)**3 for i in v) /
                         prod(t-i for i in x if i != t) for t in x)
            require(moment == h[k+1+j], m, d, j)
            checks += 1
    print("PASS ", checks, "partial fractions against independent coefficients")


def derivatives():
    """Test cancellation of the weight derivatives for F = Y + B T."""
    X, z = sp.symbols("X z")
    L, q = 7, 4
    x = list(map(sp.Integer, range(1, L+1)))
    B = prod(X-i for i in x)
    Y, T = X**2+X-2, X**3+1
    F = Y+B*T
    rows = []
    for j in range(q):
        row = []
        for i, node in enumerate(x):
            moved = x.copy()
            moved[i] = z
            h = sum(t**j*F.subs(X, t)/prod(t-u for u in moved if u != t) for t in moved)
            require(h.subs(z, node) == 0, i, j)
            derivative = h.diff(z).subs(z, node)
            require(derivative == node**j*T.subs(X, node), i, j, "rank")
            row.append(derivative)
        rows.append(row)
    from itertools import combinations
    J = sp.Matrix(rows)
    determinants = [J[:, cols].det() for cols in combinations(range(L), q)]
    require(all(determinants), "Vandermonde")
    print("PASS ", L*q, "exact derivatives and", len(determinants), "nonzero minors")


if __name__ == "__main__":
    patterns()
    placements()
    witnesses()
    coefficients()
    derivatives()
