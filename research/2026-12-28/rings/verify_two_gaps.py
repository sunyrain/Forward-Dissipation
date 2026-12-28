"""Exact modular illustrations for Two-gap recovery near generic driven rings.

Python 3.10+, NumPy. All polynomial coefficients are in ascending order.
No random inputs. The prime and input range are fixed to avoid int64 overflow.
"""
import math
import numpy as np

P = 1_000_003
assert all(P % i for i in range(2, math.isqrt(P)+1))
MAX_M = 16
# Largest unreduced dot or convolution in the script has at most
# 2*MAX_M**2+3 terms of magnitude below P**2.
assert (2*MAX_M**2 + 3)*P**2 < 2**63


def rank(a):
    a = np.array(a, dtype=np.int64) % P
    k = 0
    for i in range(a.shape[1]):
        indices = np.nonzero(a[k:, i])[0]
        if not len(indices):
            continue
        row = k + indices[0]
        a[[k, row]] = a[[row, k]]
        a[k, i:] = a[k, i:] * pow(int(a[k, i]), -1, P) % P
        a[k+1:, i:] = (a[k+1:, i:] - a[k+1:, i, None]*a[k, None, i:]) % P
        k += 1
    return k


def trim(a):
    return np.trim_zeros(np.array(a, dtype=np.int64) % P, 'b')


def rem(a, b):
    a, b = trim(a), trim(b)
    assert len(b)
    inv = pow(int(b[-1]), -1, P)
    while len(a) >= len(b):
        a[-len(b):] = (a[-len(b):] - (int(a[-1])*inv % P)*b) % P
        a = trim(a)
    return a


def coprime(a, b):
    a, b = trim(a), trim(b)
    while len(b):
        a, b = b, rem(a, b)
    return len(a) == 1


def simple(a, degree):
    a = trim(a)
    assert len(a) == degree+1
    derivative = a[1:] * np.arange(1, len(a)) % P
    return coprime(a, derivative)


def characteristic_test(u, d):
    """Charpoly and adjugate via Faddeev-LeVerrier; no eigenvalue approximations."""
    m = len(u)
    I = np.eye(m, dtype=np.int64)
    A = (np.diag(u) @ np.roll(I, 1, axis=1)
         + np.diag(d) @ np.roll(I, -1, axis=1) - np.diag(u+d)) % P
    B = I
    char = [1]
    cols = []
    for k in range(1, m+1):
        cols.append(B[:, 0].copy())
        B = A @ B % P
        c = (-int(B.trace())*pow(k, -1, P)) % P
        char.insert(0, c)
        B = (B + c*I) % P
    assert not B.any()
    assert simple(char, m)
    w = np.array(cols[::-1]).T
    assert all(coprime(row, char) for row in w)
    assert coprime(w.sum(axis=0), char)
    reciprocals = np.zeros((m, m), dtype=np.int64)
    for i in range(m):
        # Product of all entries except w_i is w_i^{-1} times a common unit.
        part = np.array([1], dtype=np.int64)
        for j in range(m):
            if j != i:
                part = rem(np.convolve(part, w[j]) % P, char)
        reciprocals[i, :len(part)] = part
    assert coprime(reciprocals.sum(axis=0), char)
    assert rank(reciprocals) == m


def transfer_test(u, d):
    """Test B by explicit polynomial matrix products."""
    m = len(u)
    determinant = math.prod(map(int, u))*math.prod(map(int, d)) % P
    for i in range(m):
        A = np.zeros((2, 2, m+1), dtype=np.int64)
        A[:, :, 0] = np.eye(2, dtype=np.int64)
        for z in range(m):
            j = (i+1+z) % m
            new = np.empty_like(A)
            new[0] = u[j]*A[1] % P
            new[1] = (-d[j]*A[0]+(u[j]+d[j])*A[1]) % P
            new[1, :, 1:] += A[1, :, :-1]
            A = new % P
        assert simple(A[1, 0], m-1)
        trace = (A[0, 0]+A[1, 1]) % P
        discr = np.convolve(trace, trace) % P
        discr[0] -= 4*determinant
        assert simple(discr, 2*m)

def tensor_rank(u, d):
    """Rank of scalar constraints alone, a stronger test than Test C."""
    m = len(u)
    n = 2*m*m+1
    k = np.zeros((n, m), dtype=np.int64)
    row = np.zeros_like(k)
    k[1], row[0] = u, 1
    for i in range(1, n):
        # row = m * alpha (I-K)^(-1), K = diag(k) S.
        row[i] = np.roll((row[:i]*k[i:0:-1]).sum(axis=0), 1) % P
        if i+1 < n:
            cross = (k[i:0:-1]*np.roll(k[:i], 1, axis=1)).sum(axis=0) % P
            k[i+1] = (-(u+d)*k[i] + d*cross) % P
    equations = [row[:i].T @ k[i:0:-1] % P for i in range(1, n)]
    return rank(np.array(equations).reshape(n-1, -1))


def elimination_test(m):
    """Linear form of (firstdiff) for a symmetric Gamma and a skew Y."""
    c = np.arange(1, m+1, dtype=np.int64)**2
    delta = c - np.roll(c, 1)
    n = m*(m-1)
    Y = np.zeros((m, m, n), dtype=np.int64)
    gamma = np.zeros_like(Y)
    k = 0
    for i in range(m):
        for j in range(i):
            Y[i, j, k], Y[j, i, k] = 1, -1
            gamma[i, j, k+n//2] = gamma[j, i, k+n//2] = 1
            k += 1
    Z = (delta[None, :, None]-delta[:, None, None])*Y
    rows = list(Y.sum(axis=1)) + list(Y[:, 0])
    for i in range(m):
        for length in range(1, m-1):
            b = (i-length) % m
            js = (b+np.arange(length)) % m
            coeff = c[(js+1) % m] - c[b]
            rows.append(coeff @ (gamma[i, js]-c[b]*Z[i, js]))
    expected = n if m >= 3 else 1
    assert rank(rows) == expected


def main():
    print("Prime", P)
    print("m   A B   forward  reverse  m^2  elimination")
    for m in range(2, MAX_M+1):
        u = 3*np.arange(1, m+1, dtype=np.int64)**2
        d = np.roll(u//3, 1)
        characteristic_test(u, d)
        transfer_test(u, d)
        forward = tensor_rank(u, d)
        reverse = tensor_rank(d[::-1], u[::-1])
        assert forward == reverse == m*m
        elimination_test(m)
        print(f"{m:2}  OK OK  {forward:5}    {reverse:5}  {m*m:3}       OK")


if __name__ == "__main__":
    main()
