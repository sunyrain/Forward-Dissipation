"""Exact finite checks for Five-Turns.tex, independent of the Lean proof."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def arithmetic():
    cases = edges = 0
    ratios = set()
    for p in range(2, 351):
        for r in range(p+1, 2*p):
            g = gcd(p, r)
            for z in range(1, g+1):
                a, b = z*(p//g), z*(r//g)
                cases += 1
                if a+b-1 < 1+3*(a-1):
                    continue
                edges += 1
                assert z == 1 and a >= 2 and b == 2*a-1 and r == 2*p-g
                assert a == 2 or 3*r >= 5*p
                assert gcd(a, b) == 1 and 1 < F(b, a) < 2
                if p in (12, 51):
                    ratios.add((p, r))
    assert ratios == {(12, 18), (12, 20), (12, 21), (12, 22), (12, 23),
                      (51, 85), (51, 99), (51, 101)}
    print("Passed", cases, "part sizes including", edges, "borderline sizes.")


def transport():
    """Search every small candidate part and both shift overlap conditions."""
    trials = full = 0
    for a, g in [(2, 2), (2, 3), (2, 4), (3, 2), (4, 2)]:
        b = 2*a-1
        p, r = a*g, b*g
        for C in combinations(range(1, p), a-1):
            c = {0, *C}
            for J in combinations(range(1, r), b-1):
                j = {0, *J}
                trials += 1
                # Test all transports obtainable from a succession of 2's and
                # 3's. The identity modulo the cycle is reached within p*r.
                states = {(tuple(sorted(c)), tuple(sorted(j)))}
                todo = list(states)
                ok = True
                while todo and ok:
                    u, v = todo.pop()
                    for k in (2, 3):
                        d = {(i+k) % p for i in u}
                        e = {(i+k) % r for i in v}
                        if any((len(d.intersection(s)), len(e.intersection(t)))
                               not in ((0, 0), (a, b)) for s, t in states):
                            ok = False
                            break
                        child = tuple(sorted(d)), tuple(sorted(e))
                        if child not in states:
                            states.add(child)
                            todo.append(child)
                if ok:
                    full += 1
                    assert c == set(range(0, p, g)) and j == set(range(0, r, g))
                    assert len(states) == g
    assert full == 5
    print("Passed", trials, "candidate initial parts with", full, "aligned pairs.")


def planar():
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    checked = 0
    for i, j in product(range(-9, 10), repeat=2):
        if i == 0 or j == 0 or i == j:
            continue
        # Pick A=(i,0) and B=(1/i,j).  Solve for the third common
        # vector by two rational inner products, without using a twist.
        A = (F(i), F(0))
        B = (F(1, i), F(j))
        C = (F(1, i), (1-F(1, i*i))/j)
        if A in (B, C) or B == C or any(dot(x, x) == 1 for x in (A, B, C)):
            continue
        X = (A, A, B, B, C, C)
        Y = []
        for t in range(6):
            support = {X[(t-k) % 6] for k in (2, 3, 4)}
            partner, = {A, B, C}-support
            Y.append(partner)
        for t in range(6):
            for k in (2, 3):
                assert dot(X[t], X[(t+k) % 6]) == 1
            for k in (2, 3, 4):
                assert dot(X[t], Y[(t+k) % 6]) == 1
            assert tuple(-v for v in X[t]) not in X
            checked += 1
    # The centered sign vector of a 3 by 2 matrix acquires a sign
    # from swapping columns and a cyclic shift from advancing rows.
    shifts = 0
    for x, y in product(range(-10, 11), repeat=2):
        if not (x or y):
            continue
        d = (x, y, -x-y)
        rows = [((1+F(t))/2, (1-F(t))/2) for t in d]
        orbit = set()
        for k in range(6):
            z = tuple(a-b for a, b in rows)
            assert z == tuple((-1)**k*d[(i+k) % 3] for i in range(3))
            orbit.add(z)
            rows = [(b, a) for a, b in rows[1:]+rows[:1]]
        assert len(orbit) == 6
        shifts += 1
    print("Passed", checked, "lag patterns and", shifts, "twisted orbits.")


def counts():
    # A simple class forces at least two extras in its successor.
    cases = 0
    for g in range(1, 10):
        for m in product(range(4), repeat=g):
            if all(k or m[(i+1) % g] >= 2 for i, k in enumerate(m)):
                assert sum(m) >= g
            cases += 1
    # Even allowing every coefficient to have either sign, a normalized
    # single-entry row cannot account for a fractional column sum.
    ranks = 0
    for a in range(3, 15):
        for extras in range(1, 6):
            for widths in product(range(2, 7), repeat=extras):
                if sum(widths) >= a:
                    assert sum(n-1 for n in widths)*2 >= a
                    ranks += 1
    print("Passed", cases, "cyclic budgets and", ranks, "support bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    arithmetic()
    transport()
    planar()
    counts()
