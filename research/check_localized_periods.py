"""Exact checks for Localized-Periods.tex, using only standard Python.

The finite field checks exercise identities of Laurent polynomials. The
endpoint examples are synthetic products and probe placements. No test
assumes a finite field version of the real arc bound or continuation.
"""
from itertools import accumulate, combinations
from math import gcd, isqrt, prod
from random import Random

P, GEN = 85765681, 31


def opposite_placements():
    count = 0
    for D in range(1, 21):
        for g in range(1, D+1):
            for k in range(1, D+2):
                hits = set()
                for h in range(k, k+g):
                    h0 = h % g - g
                    b = h-h0
                    hits.add(h % g)
                    assert -g <= h0 < 0 and b % g == 0
                    assert max(h+1, k-h0) <= D+g+1
                    # Two independent families and one common column.
                    cols = [h, *range(k), *range(b, b+k)]
                    assert len(set(cols)) == 2*k+1 and max(cols) <= 4*D
                    count += 1
                assert len(hits) == g
    return count


def move_anomalies():
    """The two adjacent gaps change, including for a set of size two."""
    count = 0
    for t in range(5, 21):
        for size in range(2, t//2+1):
            for ix in combinations(range(1, t), size-1):
                s = (0, *ix)
                gaps = [b-a for a, b in zip(s, s[1:]+(t,))]
                d = min(gaps)-1
                if not d:
                    continue
                for j, a in enumerate(gaps):
                    b = gaps[j-1]
                    if a > b:
                        continue
                    for e in range(1, d+1):
                        z = list(s)
                        z[j] += e
                        after = [v-u for u, v in zip(z, z[1:]+[z[0]+t])]
                        assert sorted(gaps) != sorted(after)
                        assert after[j-1] == b+e and after[j] == a-e
                        assert b+e > max(a, b)
                        count += 1
    return count


def roots(t):
    assert (P-1) % t == 0
    w = pow(GEN, (P-1)//t, P)
    q = [pow(w, j, P) for j in range(t)]
    assert len(set(q)) == t and pow(w, t, P) == 1
    return q


def diff(x, e):
    return [(a-x[(i+e) % len(x)]) % P for i, a in enumerate(x)]


def pairs(x):
    return [(i, a) for i, a in enumerate(x) if a]


def correlation(x, y):
    ix = pairs(x)
    t = len(x)
    return [sum(a*y[(i+j) % t] for i, a in ix) % P for j in range(t)]


def convolution(x, y):
    ix = pairs(x)
    t = len(x)
    return [sum(a*y[(j-i) % t] for i, a in ix) % P for j in range(t)]


def is_band(x, a, b):
    return all(a <= j <= b or a <= j-len(x) <= b for j, _ in pairs(x))


def fractional_classes():
    """Locate the actual overlaps in (6), including gaps within a test.

    Here the square coefficient is nonzero and the active class H can
    be strictly smaller than g. These examples are scalar, with no arcs.
    """
    count = 0
    for m in (80, 84, 90):
        z = roots(m)
        orbit = [(1+3*w)*pow(1-3*w, -1, P) % P for w in z]
        for H in (1, 2, 3):
            t = m*H
            e = D = 2*H
            g = gcd(t, e)
            assert t >= 37*D and H < g
            x = [11+i % H if i % H else orbit[i//H] for i in range(t)]
            u = diff(x, e)
            C = correlation(u, u)
            assert is_band(C, -D, D)
            j = H*(m//2-2)
            M = [a*x[(i+j) % t] % P for i, a in enumerate(u)]
            B = correlation(M, x)[j]
            assert B and min(j, t-j) > 5*D
            for slots in ((0, H), (0, 1, D), (0, D), (1, D), (1, H+1, D+1)):
                l = max(slots)+1
                y = [prod(x[(i+h) % t] for h in slots) % P for i in range(t)]
                L = correlation(u, diff(y, e))
                assert is_band(L, 1-l-D, D)
                assert convolution(C, y) == convolution(L, x)
                A = correlation(M, y)
                E = [0]*t
                for h in slots:
                    E[-h], A[j-h] = A[j-h], 0
                assert is_band(A, 1-l-D, D)
                assert convolution(C, E) == [B*l0 % P for l0 in L]
                beta = [(B*a-b) % P for a, b in zip(y, convolution(E, x))]
                assert not any(diff(beta, H))
                count += 1
    return count


def solve(A, b):
    n = len(b)
    rows = [xs+[y] for xs, y in zip(A, b)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inv = pow(rows[j][j], -1, P)
        rows[j] = [v*inv % P for v in rows[j]]
        for i in range(n):
            if i != j:
                q = rows[i][j]
                rows[i] = [(x-q*y) % P for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def evaluate(x, roots_t):
    terms = pairs(x)
    t = len(x)
    return [sum(c*roots_t[(i*k) % t] for i, c in terms) % P for k in range(t)]


def fill_roots():
    """In (14) suppress exactly 2D roots, then fill every missing twist."""
    rng = Random(2741)
    count = 0
    for D, t in ((1, 39), (2, 78), (3, 112), (4, 154), (5, 187), (6, 231)):
        z = roots(t)
        u = [rng.randint(-9, 9) for _ in range(D)] + [0]*(t-D)
        u[D] = -sum(u)
        U = evaluate(u, z)
        C = correlation(u, u)
        assert C[0] and is_band(C, -D, D)
        Chat = evaluate(C, z)
        assert Chat == [U[-i]*U[i] % P for i in range(t)]
        bad = {i for i, a in enumerate(U) if not a}
        while len(bad) < 2*D:
            bad.add(rng.randrange(t))
        assert len(bad) == 2*D
        # Form the good twists independently from the coefficients in (13).
        ix = pairs(u)
        good = {}
        for a in range(t):
            if a in bad:
                continue
            q = [0]*t
            for i, x in ix:
                for h, y in ix:
                    q[h-i] += x*y*z[(i*a) % t]
            good[a] = evaluate(q, z)
        for a in sorted(bad):
            choices = [i for i in good if (a-i) % t in good]
            assert len(choices) >= t-4*D
            J = rng.sample(choices, 2*D+1)
            A = [[z[(-j*k) % t] for j in J] for k in range(-D, D+1)]
            w = solve(A, [0]*D+[pow(C[0], -1, P)]+[0]*D)
            for k in range(t):
                assert sum(c*Chat[k-j] for j, c in zip(J, w)) % P == 1
                recovered = sum(c*good[j][k]*good[(a-j) % t][k-j]
                                for j, c in zip(J, w))
                assert recovered % P == U[a-k]*U[k] % P
                count += 1
    return count


def extremes():
    """Both implications for support, including signed cancellations."""
    rng = Random(101)
    count = 0
    for D in range(1, 7):
        t = 37*D
        for ell in range(1, D+1):
            for k in range(1, 4*D+1):
                u = [0]*t
                u[0] = u[ell] = 1
                for i in range(1, ell):
                    u[i] = rng.randint(-2, 2)
                if ell == 1:
                    u[ell] = -1
                else:
                    u[1] -= sum(u)
                assert not sum(u)
                C = correlation(u, u)
                assert C[ell] == C[-ell] == u[0]*u[ell] % P
                a0 = 1-k-D+ell
                for a in (a0-1, a0, 0, -13*D):
                    for b in (D, D+1, 13*D):
                        v = [0]*t
                        for j in range(a+1, b):
                            v[j] = rng.randint(-2, 2)
                        v[a], v[b] = -1, 1
                        L = correlation(u, v)
                        assert L[a-ell] == u[ell]*v[a] % P
                        assert L[b] == u[0]*v[b] % P
                        assert is_band(L, 1-k-D, D) == (a0 <= a and b <= D)
                        count += 1
    return count


def prefix_products(x):
    a, b = [1], [1]
    for v in 2*x:
        a.append(a[-1]*v % P)
        b.append(pow(a[-1], -1, P))

    def value(i, n):
        return a[i+n]*b[i] % P

    return value


def probe_cycle(t, D, e, d, rng):
    """Test (20)-(25) with synthetic rank-one endpoint products.

    A regular singleton has h=1. A mixed endpoint can have h different
    from one. Then F_i(n)=h_i product(c[i:i+n]) for n>0. This is realized
    algebraically by rank-one factors a_i b_(i+1)^T with b_j^T 1=1,
    b_i^T a_i=c_i and π_i a_i=h_i c_i. These are tests of the endpoint
    calculation, without any claim to realize a jump process.
    """
    m = 8*D
    M = t-d
    assert e <= D and t >= 37*D and 5*D < d <= m
    mixed = set()
    if D >= 40:
        mixed = {i % t for i in range(-D, M+D+1) if i % e == 1}
        assert 0 < len(mixed) <= D and 0 not in mixed and M not in mixed
    h = [3 if i in mixed else 1 for i in range(t)]

    def build():
        g = [rng.randint(1, 100) for _ in range(e)]
        a = [h[i]*pow(g[i], -1, P) % P for i in range(e)]
        c = [rng.randint(1, 100) for _ in range(t)]
        for i in range(-D, M+D):
            c[i] = g[(i+1) % e]*pow(g[i % e], -1, P) % P
        return g, a, prefix_products(c)

    def verify_slopes(g, a, F):
        R = F(0, t)
        assert R != 1
        totals = {n: sum(F(i, n) for i in range(t)) % P for n in range(m, m+3*e+1)}
        slopes = []
        for n in range(m, m+2*e+1):
            diff0 = (totals[n+e]-totals[n]) % P
            expect = sum(a[i]*(R*g[(i+n-t) % e]-g[(i+n) % e]) for i in range(e))
            assert diff0 == expect % P
            slopes.append(diff0)
        assert slopes[:-e] == slopes[e:]
        assert sum(slopes[:e]) % P == (R-1)*sum(a)*sum(g) % P
        return totals

    g, _, A = build()
    totals = verify_slopes(g, [pow(v, -1, P) for v in g], A)
    g, a, B = build()

    def F(i, j):
        return h[i]*B(i, j) % P

    verify_slopes(g, a, F)
    n = next(k for k in range(m, m+e) if totals[k+e] != totals[k])
    W = [((A(i, e)-1)*A((i+e) % t, n)) % P for i in range(t)]
    assert sum(W) % P == (totals[n+e]-totals[n]) % P != 0
    assert not any(W[:M-e+1])
    active = pairs(W)
    count = 0
    for i, _ in active:
        s = i+n+e-t
        assert 0 < s and s+e-1+2*D < M
    S = {}
    for j in range(1, 2*D+1):
        S[j] = sum(F(i, j) for i in range(e)) % P
        assert S[j] == sum(a[i]*g[(i+j) % e] for i in range(e)) % P
        # Prefix sums of actual probes, before applying the marker weights.
        sums = list(accumulate((F(i, j) for i in range(m+3*e+1)), initial=0))
        actual = sum(w*(sums[i+n+2*e-t]-sums[i+n+e-t]) for i, w in active)
        assert actual % P == sum(W)*S[j] % P
        count += len(active)*e
    assert S[D+e] == S[D]
    assert sum(S[j] for j in range(D, D+e)) % P == sum(a)*sum(g) % P
    return count, len(mixed)


def probes():
    rng = Random(1628)
    circles = mixed = skew = count = marks = 0
    for D in (*range(1, 8), 40, 45):
        for e in range(1, D+1) if D < 40 else [D]:
            for t in (37*D, 37*D+e-1, 37*D+e):
                for d in sorted({5*D+1, 7*D+1, 8*D}):
                    if D >= 40 and (t-d) % e == 1:
                        continue
                    c, m = probe_cycle(t, D, e, d, rng)
                    count += c
                    marks += m
                    mixed += int(bool(m))
                    skew += int(bool(t % e))
                    circles += 1
    assert mixed and skew
    return circles, skew, mixed, marks, count


if __name__ == "__main__":
    assert all(P % a for a in range(2, isqrt(P)+1))
    print("Opposite placements:", opposite_placements())
    print("Shifted gap pairs:", move_anomalies())
    print("Fractional classes:", fractional_classes())
    print("Missing-twist evaluations:", fill_roots())
    print("Extreme pairs:", extremes())
    print("Cycles, skew, mixed, mixed sites, probe placements:", *probes())
