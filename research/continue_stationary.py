"""Independent contour check of the proposed branch change. Numerical only.

The algorithm follows the raw matrix polynomial, without using the
rank-one formula for the continuation steps. Run with Python 3.12,
SymPy 1.14 and mpmath 1.3.
"""
from mpmath import mp

from check_stationary import mixing_example, other_branch, require


def numeric(A):
    return mp.matrix([[mp.mpf(int(t.p))/int(t.q) for t in row] for row in A.tolist()])


def follow(p, turns=2, subdivisions=24):
    P, _, U, D, B, rho = mixing_example(p)
    target = numeric(other_branch(P, U, D, B, rho))
    P, U, D, B = map(numeric, (P, U, D, B))
    root = mp.sqrt(mp.mpf(int(rho.p))/int(rho.q))
    vals = mp.eigsy(root*U+D/root-B, eigvals_only=True)
    edge = vals[2*p-1]
    require(edge < 0, "deviation edge")
    I = mp.eye(2*p)
    entries = [(2*i+a, 2*((i+1) % p)+b) for i in range(p) for a in range(2) for b in range(2)]

    def solve(s, K):
        for _ in range(18):
            H = B+s*I-D*K
            value = H*K-U
            if mp.norm(value, mp.inf) < mp.mpf("1e-53"):
                return K
            J = mp.matrix([[H[i, k]*(j == l)-D[i, k]*K[l, j]
                            for k, l in entries] for i, j in entries])
            step = mp.lu_solve(J, mp.matrix([-value[i, j] for i, j in entries]))
            for a, (i, j) in enumerate(entries):
                K[i, j] += step[a]
        raise ArithmeticError("Newton iteration")

    # Approach on the real axis, turn once around the first edge, then retrace.
    radii = [-edge/mp.power(2, j) for j in range(13)]
    circle = [edge+radii[-1]*mp.expjpi(mp.mpf(2*j)/subdivisions)
              for j in range(1, subdivisions+1)]
    approach = [edge+r for r in radii]
    K = P.copy()
    for j in range(turns):
        for s in approach[1:]+circle+approach[-2::-1]:
            K = solve(s, K)
        err = mp.norm(K-(P if j % 2 else target), mp.inf)
        require(err < mp.mpf("1e-44"), "sheet mismatch")
        print(f"PASS  p={p}, loop {j+1}, edge {mp.nstr(edge, 7)}, "
              f"max entry error {mp.nstr(err, 4)}")


if __name__ == "__main__":
    with mp.workdps(65):
        for period in range(1, 4):
            follow(period)
