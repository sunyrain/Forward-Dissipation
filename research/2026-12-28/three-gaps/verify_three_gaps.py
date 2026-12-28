"""Exact modular illustrations for Three-gap recovery across changes of rank and period.

Python 3.10+, NumPy. All tests are deterministic.
No random inputs. The prime and input range are fixed to avoid int64 overflow.
"""
import math
import numpy as np

P = 1_000_003
assert all(P % i for i in range(2, math.isqrt(P)+1))
MAX_M = 16
# Each matrix product has at most MAX_M terms per entry; the series
# convolution is reduced modulo P after every multiplication.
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



def network(m, d):
    """Active cycle on d vertices and m-d passive zero-count leaves."""
    U, D, O = [np.zeros((m, m), dtype=np.int64) for _ in range(3)]
    weights_inverse = np.ones(m, dtype=np.int64)
    for i in range(d):
        U[i, (i+1) % d] = 3*(i+1)**2
        D[(i+1) % d, i] = (i+1)**2
    for k in range(d, m):
        i = (k-d) % d
        O[i, k], O[k, i] = 1, 10*m+k+1
        weights_inverse[k] = O[k, i]
    W = np.diag(weights_inverse)
    assert np.array_equal(U @ W, 3*W @ D.T)
    assert np.array_equal(O @ W, W @ O.T)
    assert rank(U) == d
    Q = O - np.diag((U+D+O).sum(axis=1))
    alpha = np.zeros(m, dtype=np.int64)
    alpha[:d] = 1  # Unnormalized by d, which does not affect rank.
    return U, D, Q, alpha


def spans(m, d):
    U, D, Q, row = network(m, d)
    e = np.ones(m, dtype=np.int64)
    zero = np.zeros((m, m), dtype=np.int64)
    K, F = [zero, U], [zero, np.eye(m, dtype=np.int64)]
    nmax = 2*m
    for n in range(1, nmax):
        # Coefficients at s^(-n) in the products K K and K F.
        KK = sum((K[j] @ K[n-j] % P for j in range(1, n)), zero) % P
        KF = sum((K[j] @ F[n-j] % P for j in range(1, n)), zero) % P
        K.append((Q @ K[n] + D @ KK) % P)
        F.append(((Q+U) @ F[n] + D @ KF) % P)
    x = np.array([A @ U @ e % P for A in F[1:]])
    a = np.array([row @ A % P for A in F[1:]])
    assert rank(x) == rank(a) == m
    assert rank(a @ U) == d
    assert rank(a @ U % P @ x.T) == d


def cycle_test(max_q):
    """Check the directed-cycle polynomials at nu=2 on all binary lists."""
    from itertools import product
    for q in range(2, max_q+1):
        rates = [1]*(q-1)+[2]
        G = np.diag(rates) @ (np.roll(np.eye(q, dtype=np.int64), 1, axis=1)
                               - np.eye(q, dtype=np.int64))
        for marks in product((0, 1), repeat=q):
            if not any(marks):
                continue
            u = np.array(marks, dtype=np.int64)*rates
            cols = [u]
            for j in range(q-1):
                cols.append(G @ cols[-1] % P)
            assert rank(cols) == q


if __name__ == "__main__":
    print("Prime", P)
    print("m     tested d      full columns and rows before U; pair rank d")
    for m in range(1, MAX_M+1):
        for d in range(1, m+1):
            spans(m, d)
        print(f"{m:2}    1 through {m:2}                      OK")
    cycle_test(10)
    print("Directed binary cycles q=2..10 at nu=2: all nonzero lists OK")
