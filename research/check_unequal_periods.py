"""Finite checks for Unequal-Periods.tex, using only standard Python."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random


def moves():
    """Check both directions of the change of gap, including unequal cut sizes."""
    count = 0
    for D in range(1, 16):
        q = 1024*D
        L = q-D
        for r in range(L, q):
            for p in range(r+1, q+1):
                e = p-r
                for first, last in product(range(D, D+5), repeat=2):
                    # Shortening the final gap, then lengthening the first one.
                    assert last-e >= r-L and first+e >= p-L
                    # Lengthening the initial gap, then shortening the final one.
                    assert first >= r-L and last >= p-L
                    assert first+last == first+e+last-e
                    count += 2
    return count


# A finite specialization of the polynomial identities. Powers of 3 modulo
# 257 allow the root evaluations and inverse transform to be checked exactly.
P = 257


def correlation(x, y):
    return [sum(a*y[(i+j) % len(y)] for i, a in enumerate(x)) % P for j in range(len(x))]


def multiply(x, y):
    z = [0]*len(x)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[(i+j) % len(x)] += a*b
    return [v % P for v in z]


def difference(x, e):
    return [(a-x[(i+e) % len(x)]) % P for i, a in enumerate(x)]


def radius(x, r):
    return not any(a for i, a in enumerate(x) if min(i, len(x)-i) > r)


def fractional_orbits():
    """Exercise the nonzero B case without imposing the physical arc bound."""
    cases = 0
    for n in (64, 128):
        root = pow(3, 256//n, P)
        powers = [3*pow(root, i, P) % P for i in range(n)]
        assert len(set(powers)) == n and 1 not in powers
        x = [((1+t)*pow(1-t, -1, P)) % P for t in powers]
        assert len(set(x)) == n
        for e in (1, 2, 7):
            u = difference(x, e)
            C = correlation(u, u)
            assert radius(C, e)
            for h in (1, 2, 3, 6):
                y = [a*x[(i+h) % n] % P for i, a in enumerate(x)]
                L = correlation(u, difference(y, e))
                assert radius(L, e+h)
                assert multiply(C, y) == multiply(L, x)
                for j in (n//2, n//2-4, n//2+3):
                    m = [a*x[(i+j) % n] % P for i, a in enumerate(u)]
                    X, Y = correlation(m, x), correlation(m, y)
                    B = X[j]
                    assert B
                    X[j] = 0
                    assert radius(X, e)
                    E = [0]*n
                    for k in (0, -h):
                        E[k], Y[j+k] = Y[j+k], 0
                    assert radius(Y, e+h)
                    assert multiply(C, E) == [B*t % P for t in L]
                    prediction = [a*pow(B, -1, P) % P for a in multiply(E, x)]
                    beta = [(a-b) % P for a, b in zip(y, prediction)]
                    assert len(set(beta)) == 1
                    cases += 1
    return cases


def eval_all(coeff, roots):
    nz = [(i, a) for i, a in enumerate(coeff) if a]
    return [sum(a*roots[(i*k) % len(roots)] for i, a in nz) % P
            for k in range(len(roots))]


def vandermonde(nodes, w):
    """Solve sum b_j node_j^k = 1_{k=w} for k from zero to 2w."""
    n = len(nodes)
    assert n == 2*w+1
    rows = [[pow(x, k, P) for x in nodes]+[int(k == w)] for k in range(n)]
    for k in range(n):
        factor = pow(rows[k][k], -1, P)
        rows[k] = [v*factor % P for v in rows[k]]
        for i in range(n):
            if i != k:
                rows[i] = [(a-rows[i][k]*b) % P for a, b in zip(rows[i], rows[k])]
    return [(x[-1]*pow(y, w, P)) % P for x, y in zip(rows, nodes)]


def fill_missing():
    """Fill excluded Fourier coordinates, with actual missing frequencies."""
    n = 256
    roots = [pow(3, i, P) for i in range(n)]
    assert len(set(roots)) == n
    inverse = [roots[-i] for i in range(n)]
    count = 0
    for e in (1, 2, 4, 6):
        # One defect with both neighbors changing and a wider second test.
        x = [0]*n
        x[0] = x[e] = 1
        x[-e] = -2
        u = difference(x, e)
        v = difference([(i+1 if i <= e+4 else 0) for i in range(n)], e)
        U, V, X = [eval_all(row, roots) for row in (u, v, x)]
        C = correlation(u, u)
        assert radius(C, 3*e) and C[0]
        CC = eval_all(C, roots)
        assert CC == [U[i]*U[-i] % P for i in range(n)]
        visible = {i for i in range(n) if X[-i]}
        assert 0 < n-len(visible) <= 8*e
        for a in sorted(set(range(n))-visible):
            w = 4*e
            choices = [b for b in sorted(visible) if (a-b) % n in visible][:2*w+1]
            weights = vandermonde([inverse[b] for b in choices], w)
            target = [U[(a-j) % n]*V[j] % P for j in range(n)]
            recovered = [0]*n
            for b, z in zip(choices, weights):
                for j in range(n):
                    left = U[(b-j) % n]*V[j]
                    right = U[(a-j) % n]*U[(j-b) % n]
                    assert (left*right-target[j]*CC[(j-b) % n]) % P == 0
                    recovered[j] += z*left*right
            assert all((x-C[0]*y) % P == 0 for x, y in zip(recovered, target))
            coeff = [v*pow(n, -1, P) % P for v in eval_all(target, inverse)]
            assert radius(coeff, 3*e+4)
            count += 1
    return count


def periodic_remainders():
    """Cover all support masks on a full set of residues modulo g."""
    cases = 0
    for g in range(1, 14):
        for mask in range(1, 1 << g):
            I = [i for i in range(g) if mask >> i & 1]
            H = gcd(g, *(i-I[0] for i in I))
            groups = [{i} for i in range(g)]
            for h in range(3, 3+g):
                gather = {(i-h) % g for i in I}
                combined = set.union(*(s for s in groups if s & gather))
                groups = [s for s in groups if not (s & gather)]+[combined]
            assert sorted(map(sorted, groups)) == [list(range(i, g, H)) for i in range(H)]
            cases += 1
    return cases


def products(word):
    # Prefix quotients on two periods, including windows crossing zero.
    cumulative = [Fraction(1)]
    for value in word+word:
        cumulative.append(cumulative[-1]*value)

    def value(start, n):
        i = start % len(word)
        return cumulative[i+n]/cumulative[i]

    return value


def slopes():
    """Formulae (17)--(20) at every residue of both variable lengths."""
    rng = Random(152183)
    cases = 0
    for e in range(1, 7):
        for t in [79, 80, 83]+([1024] if e == 1 else []):
            d = 12 if t < 100 else 332
            m0 = 18 if t < 100 else 340
            k = e
            h = [rng.randint(1, 7) for _ in range(e)]
            w = [rng.randint(-5, 6) for _ in range(e)]
            a = [Fraction(h[(i+1) % e], h[i % e]) if i < t-d else Fraction(1)
                 for i in range(t)]
            a[-1] = Fraction(5, 3)
            W = [w[i % e] if i < t-d else rng.randint(-3, 5) for i in range(t)]
            R = prod(a)
            assert R != 1
            Q = lambda i, n: Fraction(h[(i+n) % e], h[i % e])
            F = products(a)

            def labels(n):
                return sum(F(i, n) for i in range(t))

            def inserted(m, l):
                return sum(F(j-m, m)*W[j]*F(j+k, l) for j in range(t))

            first = second = 0
            for m in range(m0, m0+e):
                diff = labels(m+e)-labels(m)
                assert diff == sum(R*Q(i, m-t)-Q(i, m) for i in range(e))
                first += diff
                for l in range(m0, m0+e):
                    assert m+e+k+l <= t-d
                    z = inserted(m+e, l)-inserted(m, l)
                    assert z == sum((R*Q(j-m+t, m-t)-Q(j-m, m))*w[j]*Q(j+k, l)
                                    for j in range(e))
                    second += z
                    cases += 1
            assert first == (R-1)*sum(h)*sum(Fraction(1, x) for x in h)
            assert second == first*sum(w)
    return cases


def mixed_arcs():
    """Partial transforms of an independent group may be nonmultiplicative.

    Construct an e-periodic sequence of groups with singleton boundaries.
    Change the sequence across one interval, keeping a guard of one
    regular period on each side. Test every arc on a full cycle directly.
    """
    rng = Random(3297)
    cases = 0

    def make(length, value):
        block = [[Fraction(1) for _ in range(length+1)] for _ in range(length)]
        for i in range(length):
            for j in range(i+1, length+1):
                block[i][j] = Fraction(rng.randint(1, 9), rng.randint(1, 9))
        block[0][length] = value
        return block

    for layout in [[2, 1], [2, 3], [1, 2, 3], [3, 1, 2, 2]]:
        e = sum(layout)
        D = max(layout)-1
        gamma = [rng.randint(1, 5) for _ in layout]
        template = [make(n, Fraction(gamma[(i+1) % len(layout)], gamma[i]))
                    for i, n in enumerate(layout)]
        for tail in range(len(layout)):
            # Regular interval ends at a possibly different phase.
            regular = template*10 + template[:tail]
            extra = template[tail:]+template+[make(2, Fraction(5, 4))]+template
            blocks = regular+extra
            slots = [(b, i) for b in blocks for i in range(len(b))]
            t = len(slots)
            d = sum(map(len, extra))
            N = t-d
            F = [[Fraction(1)] for _ in range(t)]
            for i in range(t):
                for j in range(t):
                    b, k = slots[(i+j) % t]
                    start = max(0, k-j)
                    before = j-(k-start)
                    F[i].append(F[i][before]*b[start][k+1])
            T = F[0][t]
            assert T == Fraction(5, 4)
            b = [F[i-D+e][D+1]/F[i-D+e][D] for i in range(e)]
            G = [Fraction(1)]
            for ratio in b:
                G.append(G[-1]*ratio)
            assert G.pop() == 1
            A = [F[i][D]/G[(i+D) % e] for i in range(e)]
            assert any(A[i]*G[i] != 1 for i in range(e))
            for i in range(N+1):
                if slots[i][1] == 0:
                    assert A[i % e]*G[i % e] == 1
                for j in range(i, N+1):
                    if j-i >= D or not slots[i][1] or not slots[j][1]:
                        assert F[i][j-i] == A[i % e]*G[j % e]
                        cases += 1
            assert sum(sum(row[D:D+e]) for row in F[:e]) == sum(A)*sum(G)
            for n in range(d+D, N-e+1):
                diff = sum(row[n+e]-row[n] for row in F)
                desired = sum(A[i]*(T*G[(i+n-t) % e]-G[(i+n) % e]) for i in range(e))
                assert diff == desired
                cases += 1
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(f"Checked {moves()} gap transfers and {periodic_remainders()} remainder supports.")
    print(f"Checked {fractional_orbits()} nonzero square tests and {fill_missing()} Fourier recoveries.")
    print(f"Checked {slopes()} insertions and {mixed_arcs()} identities on mixed groups.")


if __name__ == "__main__":
    main()
