"""Exact finite checks for 'Shortening forward-passage measurements'.

Run with Python 3 and SymPy. All data below are generated in this file.
This checks examples and identities only, not the analytic arguments.
"""

from itertools import permutations, product
from math import ceil
import sympy as sp


def test_recurrence():
    """Independent recurrences for physical K and normalized T at infinity."""
    U = sp.Matrix([[1, 3, 1], [0, 1, 2], [2, 1, 0]])
    D = U.T / 4
    Q = sp.Matrix([[-9, 1, 2], [1, -11, 1], [2, 1, -7]])
    assert U.det() and D.det()
    I, Z = sp.eye(3), sp.zeros(3)
    order = 9

    def convolution(a, b, n):
        return sum((a[i] * b[n-i] for i in range(n+1)), Z)

    def series(U, D):
        C, L = U + D + Q, U - D
        K, T, S = [Z, U], [Z, U], [Z, U]
        for n in range(1, order):
            K.append(Q*K[n] + D*convolution(K, K, n))
            T.append(K[n+1] + sum((K[i]*T[n+1-i] for i in range(1, n+1)), Z))
            cross = sum((S[i]*S[n+1-i] for i in range(1, n+1)), Z)
            S.append(C*(S[n]+convolution(S, S, n)) + L*S[n] - cross)
        assert S == T
        assert T[2] == (Q+U)*U
        return T

    plus = series(U, D)
    minus = [-I] + [-a for a in series(D, U)[1:]]
    C, L = U + D + Q, U - D
    for T in (plus, minus):
        P = [T[n] + convolution(T, T, n) for n in range(order+1)]
        assert P[0] == Z
        for n in range(order):
            assert P[n+1] - C*P[n] == (U if n == 0 else Z) + L*T[n]
    print("Quadratic and opposite infinity charts, noncommuting matrices: orders 1..9 OK")


def test_last_growth():
    """Construct an exact three-dimensional example over Q(omega)(x)."""
    x, w = sp.symbols("x w")
    k = sp.Rational(1, 3)
    U = sp.Matrix([[w, 0, 0], [1, 1, 0], [0, 1, k*w]])
    D = sp.Matrix([[k*w**2, 0, 0], [0, k, 0], [0, 1, w**2]])
    Q = sp.Matrix([[0, 0, 0], [0, 0, 0], [0, -1, 0]])
    s = 1/x + k*x
    C, L = U + Q + D, U - D
    I = sp.eye(3)

    def vanishes(expr):
        p, q = sp.fraction(sp.cancel(expr))
        rem = lambda a: sp.rem(a, w*w+w+1, w).expand()
        assert rem(q) != 0
        return rem(p) == 0

    a, b, c = (u*x/(1-u*x) for u in (w, 1, k*w))
    y = (1+a+b)/(s-C[2, 2])
    z = (1+a+a*(1+a))/((s-C[1, 1])*(1+a+b)-L[1, 1])
    T = sp.Matrix([[a, 0, 0], [z, b, 0], [0, y, c]])
    for entry in (s*I-C)*T*(I+T) - U - L*T:
        assert vanishes(entry)
    assert not vanishes(y*z)
    assert T[2, 0] == 0
    assert (T*T)[2, 0] == y*z
    for i in range(3):
        for j in range(3):
            assert vanishes(sp.limit(s*T[i, j], x, 0) - U[i, j])
            assert vanishes(sp.limit(s*(T+I)[i, j], x, sp.oo) + D[i, j])
    print("Terminal one-dimensional steps, exact complex example: 1 -> 2 -> 3 OK")

def test_permutations():
    """Exhaust all subgroups of the signed permutation groups in Lemma 3."""
    for k in (1, 2, 3):
        indices = tuple(range(k))
        elements = list(product(permutations(indices), product((0, 1), repeat=k)))
        number = {x: i for i, x in enumerate(elements)}
        one = number[(indices, (0,)*k)]

        def compose(i, j):
            p, a = elements[i]
            q, b = elements[j]
            return number[(tuple(p[q[z]] for z in indices),
                           tuple(b[z] ^ a[q[z]] for z in indices))]

        table = [[compose(i, j) for j in range(len(elements))]
                 for i in range(len(elements))]

        def adjoin(G, g):
            generators = list(G) + [g]
            known, pending = {one}, [one]
            while pending:
                j = pending.pop()
                for i in generators:
                    h = table[i][j]
                    if h not in known:
                        pending.append(h)
                        known.add(h)
            return frozenset(known)

        groups = {frozenset([one])}
        todo = list(groups)
        while todo:
            G = todo.pop()
            for g in range(len(elements)):
                if g not in G:
                    H = adjoin(G, g)
                    if H not in groups:
                        groups.add(H)
                        todo.append(H)
        n = passed = 0
        for G in groups:
            actions = [elements[i] for i in G]
            if not any(p[0] == 0 and a == (1,) + (0,)*(k-1) for p, a in actions):
                continue
            n += 1
            orbits = [{p[i] for p, a in actions} for i in indices]
            if not all(any(a[i] for p, a in actions for i in orb) for orb in orbits):
                continue
            passed += 1
            assert any(sum(a) == k for p, a in actions)
        print(f"Signed permutations k={k}: {len(groups)} subgroups, "
              f"{n} with edge action, {passed} meeting all hypotheses, all pass")


def test_lengths():
    for M in range(1, 301):
        for d in range(1, M+1):
            for e in range(1, M+1):
                if d + e <= M:
                    continue
                hi, lo = max(d, e), min(d, e)
                assert 2*hi > M
                if ceil(hi/2)+lo+1 > M:
                    assert M // lo <= 3
        if M >= 4:
            assert ceil(M/2)+M <= 2*M-2
    print("Sufficient-length arithmetic: all period pairs at M = 1..300 OK")


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    test_recurrence()
    test_last_growth()
    test_permutations()
    test_lengths()
