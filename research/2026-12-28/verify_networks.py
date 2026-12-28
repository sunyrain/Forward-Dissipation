"""Check selected finite-state identities using fractions only (Python 3.9+).

The global design and stability proofs are analytic. This script tests finite
instances, including a periodic chain and a transient entrance phase.
"""
from fractions import Fraction as F


def matrix(rows):
    return [[F(x) for x in row] for row in rows]


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def mul(x, y):
    assert len(x[0]) == len(y)
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*y)] for row in x]


def add(x, y):
    assert len(x) == len(y) and len(x[0]) == len(y[0])
    return [[a+b for a, b in zip(rx, ry)] for rx, ry in zip(x, y)]


def scale(x, c):
    return [[a*c for a in row] for row in x]


def sub(x, y):
    return add(x, scale(y, -1))


def inv(x):
    n = len(x)
    a = [r+s for r, s in zip(x, eye(n))]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[k], a[j] = a[j], a[k]
        a[j] = [z/a[j][j] for z in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [u-a[i][j]*v for u, v in zip(a[i], a[j])]
    y = [row[n:] for row in a]
    assert mul(x, y) == eye(n)
    return y


def transpose(a):
    return [list(col) for col in zip(*a)]


def steady_check(u, d, qmat, k0, ks, alpha, pi, p, v, s, root, hvec):
    n = len(u)
    zero = scale(eye(n), 0)
    ones = matrix([[1]]*n)
    assert mul(p, u) == scale(mul(transpose(d), p), v)
    assert mul(p, qmat) == mul(transpose(qmat), p)
    gen = add(add(u, d), qmat)
    assert mul(gen, ones) == scale(ones, 0)
    assert mul(pi, gen) == scale(pi, 0)
    current = mul(mul(pi, sub(u, d)), ones)[0][0]
    assert current > 0
    for node, k in ((F(0), k0), (s, ks)):
        assert add(add(u, mul(sub(qmat, scale(eye(n), node)), k)),
                   mul(d, mul(k, k))) == zero
        assert all(min(row) >= 0 and sum(row) <= 1 for row in k)
    assert mul(k0, ones) == ones
    assert mul(alpha, k0) == alpha
    assert mul(ks, hvec) == scale(hvec, root)
    tilted = add(add(scale(u, 1/root), qmat), scale(d, root))
    assert mul(tilted, hvec) == scale(hvec, s)
    reflected = add(add(scale(u, root/v), qmat), scale(d, v/root))
    assert mul(p, tilted) == mul(transpose(reflected), p)
    projection = mul(ones, alpha)
    for r, tau in ((F(1), F(1)), (F(1, 10), F(2)), (F(1, 10**6), F(1))):
        eta = r*tau

        def visible(k):
            return scale(mul(k, inv(sub(eye(n), scale(k, 1-eta)))), eta)

        h0, hs = visible(k0), visible(ks)
        assert mul(h0, ones) == ones
        assert mul(alpha, h0) == alpha
        lhs = inv(add(sub(eye(n), h0), projection))
        rhs = mul(sub(eye(n), scale(k0, 1-eta)), inv(add(sub(eye(n), k0), projection)))
        deviations = sub(eye(n), projection)
        assert mul(lhs, deviations) == mul(rhs, deviations)
        w = (1/root-(1-eta))/eta
        assert 1-eta+eta*w == 1/root
        assert mul(hs, hvec) == scale(hvec, 1/w)
        col = ones
        for length in range(1, 2*n+2):
            nxt = mul(hs, col)
            assert nxt == add(scale(mul(ks, col), eta), scale(mul(ks, nxt), 1-eta))
            # For these examples the stationary values are powers of 1/w.
            assert mul(alpha, nxt)[0][0] == (1/w)**length
            col = nxt
    return current


def examples():
    for n in (1, 2, 3, 5):
        forward = matrix([[int(j == (i+1) % n) for j in range(n)] for i in range(n)])
        u = scale(forward, 3)
        d = transpose(forward)
        qmat = scale(eye(n), -4)
        pi = matrix([[F(1, n)]*n])
        s, root = F(5, 2), F(1, 2)
        j = steady_check(u, d, qmat, forward, scale(forward, root),
                         pi, pi, scale(eye(n), F(1, n)), F(3), s, root, matrix([[1]]*n))
        assert j == 2
        print("Homogeneous phase cycle, period", n, "base current", j)
    # State 1 is transient for the passage kernel, despite irreducibility of G.
    u = matrix([[3, 0], [0, 0]])
    d = matrix([[1, 0], [0, 0]])
    qmat = matrix([[-7, 3], [1, -1]])
    k0 = matrix([[1, 0], [1, 0]])
    ks = matrix([[F(1, 2), 0], [F(1, 4), 0]])
    current = steady_check(u, d, qmat, k0, ks, matrix([[1, 0]]),
                           matrix([[F(1, 4), F(3, 4)]]),
                           matrix([[F(1, 4), 0], [0, F(3, 4)]]),
                           F(3), F(1), F(1, 2), matrix([[1], [F(1, 2)]]))
    assert current == F(1, 2)
    print("Transient entrance phase, rank one, base current", current)


def counts():
    print("M  maximum length  scalar outputs  lifted dimension  log2(D_M)")
    for m in (1, 2, 3, 4, 5, 10):
        length = 2*m-1
        points = 2*m*m+2*m+3
        primary = 2*m*m+m*(m-1)+3*m+3
        auxiliary = m*m+points*(m*m+m*length)
        dimension = 1+2*(primary+auxiliary)
        assert dimension == 1+2*(4*m*m+2*m+3+points*(m*m+m*length))
        assert points > 2*(m*m+m+1)
        print(m, length, points, dimension, 10*(dimension+7))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    examples()
    counts()
    print("PASS rational network identities and lifted variable counts.")
