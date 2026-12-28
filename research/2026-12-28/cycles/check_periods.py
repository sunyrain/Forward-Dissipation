"""Exact illustrations for Period-Blocks.tex. Python 3.12 and SymPy 1.14.

No numerical linear algebra, and no assertions about the analytic continuation
of a general family are inferred from this suite. Run without -O.
"""
from math import gcd

from sympy import Matrix, Rational as R, diag, eye, ones, zeros


def positive(A):
    return all(x > 0 for x in A)


def nonnegative(A):
    return all(x >= 0 for x in A)


def phase(d, z, vec):
    return z * diag(*vec) * shift(d) * diag(*[1 / x for x in vec])


def shift(d):
    return Matrix(d, d, lambda i, j: int(j == (i + 1) % d))


def make_ring(d):
    """Force the returning Perron equation at a positive rational frequency."""
    s, v, z = R(11), R(3), R(1, 11)
    w = Matrix([1 + R((3 * i + i * i) % 11, 12) for i in range(d)])
    mat = zeros(d)
    for i in range(d):
        j = (i + 1) % d
        k = (i - 1) % d
        mat[i, i] += z * w[j] / v - w[i]
        mat[i, k] += w[k] / z - w[i] / v
    u = mat.inv() * (s * w)
    assert min(u) > 0 and max(u) < 3
    U = diag(*u) * shift(d)
    D = U.T / v
    one = ones(d, 1)
    Q = -diag(*((U + D) * one))
    assert (U + Q + D) * one == zeros(d, 1)
    tilt = U / z + Q + z * D - s * eye(d)
    assert tilt.T * w == zeros(d, 1)
    f, = tilt.nullspace()
    assert positive(f)
    pi, = (U + Q + D).T.nullspace()
    pi = pi / sum(pi)
    assert positive(pi)
    j = (pi.T * (U - D) * one)[0]
    assert j > 0
    return U, D, Q, s, v, z, f, w, pi


def transform(K, tau, h):
    return tau * K * (eye(K.rows) - h * K).inv()


def scalar(A):
    assert A.shape == (1, 1)
    return A[0]


def powers(A, n):
    out = [eye(A.rows)]
    for _ in range(n):
        out.append(out[-1] * A)
    return out


def test_ring(d):
    U, D, Q, s, v, z, f, w, pi = make_ring(d)
    I = eye(d)
    one = ones(d, 1)
    alpha = one.T / d
    n = d + 2
    checks = 0
    for x, u, right, ret in [(R(0), R(1), one, pi), (s, z, f, w)]:
        A = phase(d, u, right)
        B = phase(d, v / u, ret)
        for K, zz in [(A, u), (B, v / u)]:
            assert U + (Q - x * I) * K + D * K**2 == zeros(d)
            assert K**d == zz**d * I
            assert nonnegative(K) and nonnegative(K.inv())
        assert max(A * one) <= 1
        if x == 0:
            assert alpha * A == alpha
        else:
            assert min(B * one) >= s / 2
        # A singular 2d-state lift. Both counted transitions reset the
        # internal mark uniformly, so both passage matrices kill the
        # antisymmetric subspace. Use block products via V and W.
        V = Matrix(2 * d, d, lambda i, j: int(i // 2 == j))
        W = V.T / 2
        assert W * V == I
        Uh, Dh = V * U * W, V * D * W
        Qh = diag(*[Q[i // 2, i // 2] for i in range(2 * d)])
        assert Uh.T == v * Dh and Uh.rank() == d
        assert (Uh + Qh + Dh) * ones(2 * d, 1) == zeros(2 * d, 1)
        for K in (A, B):
            T = V * K * W
            assert Uh + (Qh - x * eye(2 * d)) * T + Dh * T**2 == zeros(2 * d)
        for r in (R(0), R(1, 50)):
            tau = R(5, 4)
            h = 1 - r * tau
            Y = -transform(B, tau, h)
            assert positive(Y)
            assert tau * I - h * Y == -Y * B.inv()
            assert -transform(V * B * W, tau, h) == V * Y * W
            if x == 0:
                arr = [(-1)**n * scalar(alpha * (-Y)**(n - k)
                         * (tau * I - h * Y)**k * one) for k in range(n + 1)]
                assert min(arr) > 0
                for k in range(n + 1 - d):
                    assert arr[k + d] == arr[k] / v**d
                    checks += 1
                continue
            X = transform(A, tau, h)
            assert positive(X)
            ell = alpha * (X + Y)
            assert positive(ell)
            for t in (R(1), R(3, 4), R(2, 9)):
                con = tau * t
                h1 = 1 - r * con
                arr = [R(1)] * (n + 1)
                for sign, T, Z, root in [(1, A, X, u), (-1, B, Y, v / u)]:
                    H = sign * Z
                    pol = con * I + h1 * H
                    C = (1 - t) * I + t * T.inv()
                    assert pol == H * C
                    assert nonnegative(C**d - (t**d * I +
                        d * (1 - t) * t**(d - 1) * T) / root**d)
                    hp, pp, cp = (powers(matrix, n) for matrix in (H, pol, C))
                    fixed_row = ell * Z**n
                    for k in range(n + 1):
                        val = sign**n * scalar(ell * hp[n - k] * pp[k] * one)
                        alt = scalar(fixed_row * cp[k] * one)
                        assert 0 < val == alt
                        arr[k] *= val
                lower = v**(-d) * t**(2 * d) * (1 + d * s * (1 - t) / (2 * t))
                for k in range(n + 1 - d):
                    ratio = arr[k + d] / arr[k]
                    if t == 1:
                        assert ratio == lower
                    else:
                        assert ratio > lower
                    checks += 1
    return checks


def check_cycles(limit):
    total = leaps = 0
    for a in range(1, limit + 1):
        for b in range(1, limit + 1):
            g = gcd(a, b)
            n = a + b - g
            used = set()
            idx = forward = backward = 0
            while idx not in used:
                used.add(idx)
                if idx < a:
                    idx += b
                    forward += 1
                else:
                    idx -= a
                    backward += 1
                leaps += 1
                assert 0 <= idx <= n
            assert used == set(range(0, n + 1, g)) and idx == 0
            assert forward == a // g and backward == b // g
            assert forward * b == backward * a
            total += 1
    return total, leaps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    total, leaps = check_cycles(48)
    print(f"cycles 1..48: {total} ordered pairs, {leaps} steps")
    count = 0
    for d in range(1, 9):
        checks = test_ring(d)
        print(f"d={d} m={d},{2*d}: ring and singular lift OK; {checks} ratios")
        count += checks
    print(f"exact zero-frequency and two-branch ratio tests: {count}")
    print("all finite checks passed")
