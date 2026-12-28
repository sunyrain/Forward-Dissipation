"""Exact checks for Localizing deviations from phase aggregation.

Run with Python 3 and SymPy. The rate examples are admissible finite counters.
An additional algebra-only test prescribes L and checks the returned chart
at a rational point. No finite check proves the asymptotic stability theorem.
"""
from itertools import combinations
import sympy as S

Qrat = S.Rational


def group_indices(sizes):
    return [list(range(sum(sizes[:i]), sum(sizes[:i+1])))
            for i in range(len(sizes))]


def model(kind):
    """Return normalized U,D,Q,c,P,labels plus the expected passage orders."""
    d = 6
    sizes = [1] * d
    if kind in ("skip", "aggregate", "pure"):
        sizes[0] = 2
    elif kind in ("rank_two", "irregular"):
        sizes[:2] = [2, 2]
    elif kind == "opposite":
        sizes[0] = sizes[3] = 2
    else:
        raise ValueError(kind)
    labels = group_indices(sizes)
    m = sum(sizes)
    U0, O = S.zeros(m), S.zeros(m)
    h, v = S.Integer(1), S.Integer(4)
    masses = [S.Integer(1)] * m
    orders = [1] * d
    if kind == "aggregate":
        masses[0] = masses[1] = Qrat(1, 2)
    if kind == "irregular":
        masses = [S.Integer(i+1) for i in range(m)]
        h = Qrat(999, 1000)
    P = S.diag(*masses) / sum(masses)
    for i, ix in enumerate(labels):
        nxt = labels[(i+1) % d]
        U0[ix[0], nxt[0]] = 1
        if len(ix) == 2:
            # Conductances maintain detailed balance even with unequal masses.
            rate = 2 if kind == "opposite" and i == 3 else 1
            a, b = ix
            O[a, b] = rate
            O[b, a] = rate * P[a, a] / P[b, b]
    if kind in ("skip", "opposite", "rank_two"):
        for i, ix in enumerate(labels):
            if len(ix) == 1:
                continue
            nxt = labels[(i+1) % d]
            if kind == "rank_two" and i == 0:
                U0[ix[1], nxt[1]] = 1
            else:
                U0[ix[0], nxt[0]], U0[ix[1], nxt[0]] = 0, 1
                orders[i] = 2
    elif kind == "aggregate":
        U0[labels[-1][0], 0] = U0[labels[-1][0], 1] = Qrat(1, 2)
        U0[1, labels[1][0]] = 1
    elif kind == "pure":
        U0[labels[-1][0], 1] = 2
        U0[1, labels[1][0]] = 3
    elif kind == "irregular":
        U0[labels[-1][0], 1] = 2
        U0[0:2, 2:4] = S.Matrix([[2, 1], [3, 4]])
        U0[3, 4] = 3
    D0 = P.inv() * U0.T * P / v
    Q = O - S.diag(*list((U0 + D0 + O) * S.ones(m, 1)))
    assert Q.T * P == P * Q
    assert U0.T * P == v * P * D0
    assert (Q + U0 + D0) * S.ones(m, 1) == S.zeros(m, 1)
    c = 1 / (v*h*h)
    return h*U0, D0/h, Q, c, P, labels, orders


def selector(m, ix):
    return S.eye(m)[:, ix]


def longest_run(flags):
    best = run = 0
    assert not all(flags)
    for flag in flags * 2:
        run = run + 1 if flag else 0
        best = max(best, run)
    return best

def limit_weights(U, D, Q, labels):
    """Compute limiting beta rows from entire products, not projected rates."""
    m = U.rows
    d = len(labels)
    depth = 2 * m + 2
    Z = S.zeros(m)
    K = [Z, U]
    for k in range(2, depth+1):
        K.append(Q*K[k-1] + D*sum((K[i]*K[k-1-i] for i in range(1, k-1)), Z))
    assert K[2] == Q * U
    assert K[3] == Q**2 * U + D * U**2
    single = next(i for i, ix in enumerate(labels) if len(ix) == 1)
    rows = [None] * d
    orders = [None] * d
    e = S.ones(m, 1)
    zero = S.zeros(1, m)
    poly = [S.eye(m)[labels[single][0], :]] + [zero]*depth
    degree = 0
    for k in range(d):
        i = (single+k) % d
        lead = poly[degree]
        rows[i] = lead / (lead*e)[0]
        assert all(x >= 0 for x in rows[i])
        nxt = [sum((poly[j]*K[n-j] for j in range(degree, n)), zero)
               for n in range(depth+1)]
        high = next(n for n, row in enumerate(nxt) if row != zero)
        orders[i] = high-degree
        poly, degree = nxt, high
    return S.Matrix.vstack(*rows), orders


def test_localization(kind):
    U, D, Q, c, P, phases, expected_orders = model(kind)
    d, m = len(phases), U.rows
    beta, orders = limit_weights(U, D, Q, phases)
    assert orders == expected_orders, (kind, orders)
    g = beta * P.inv() * beta.T
    W = P.inv() * beta.T * g.inv()
    assert beta * W == S.eye(d)
    Proj = W * beta
    R = D * Proj
    assert Proj**2 == Proj and P * Proj == Proj.T * P
    assert Proj * U == Proj * U * Proj and Proj * R == R
    A, B = Q*U, Q**2*U + D*U**2
    M = Proj * (A*R*A - (B-R*U**2)*R*U) * Proj
    M1 = Proj*A*R*A*Proj - Proj*B*R*U + R*U**2*R*U
    assert M1 == M
    assert R*M*R == R*A*R*A*R - R*B*R*U*R + R**2*U**2*R*U*R
    mtx = beta * M * W
    support = {}
    aligned = []
    squares = 0
    for i in range(d):
        j, k = (i+1) % d, (i-1) % d
        z = U * W[:, j]
        u = (beta[i, :]*z)[0]
        assert z != S.zeros(m, 1)
        assert beta[i, :]*U == u*beta[j, :]
        r = c*u*g[j, j]/g[i, i]
        assert D * W[:, i] == r*W[:, j]
        calc = r*((beta[i, :]*Q*z)[0]**2 - u*(beta[i, :]*Q**2*z)[0]
                  - u*(beta[i, :]*(D-R)*U*z)[0])
        assert mtx[i, j] == calc
        assert all(not mtx[i, l] for l in range(d) if l != j)
        if calc:
            support[i+1] = calc
        aligned.append(z == u*W[:, i])
        if aligned[-1]:
            squares += 1
            assert u > 0
            qres = Q*W[:, i] - (beta[i, :]*Q*W[:, i])[0]*W[:, i]
            ures = U*W[:, i] - (beta[k, :]*U*W[:, i])[0]*W[:, k]
            assert calc == -r*u*u*g[i, i]*((qres.T*P*qres)[0]
                                            + c*(ures.T*P*ures)[0])
    assert M == W * mtx * beta
    assert len(support) <= 2*(m-d)
    if kind == "skip":
        assert support == {2: -Qrat(1, 16)}
    if kind == "rank_two":
        assert support == {1: -Qrat(1, 4), 3: -Qrat(1, 16)}
        assert U.rank() == d+1
    if kind == "opposite":
        assert support == {2: -Qrat(1, 16), 5: -Qrat(1, 16)}
        ac = beta*A*W
        assert (ac[0, 1], ac[3, 4]) == (1, 2)
    if kind in ("skip", "rank_two", "opposite"):
        assert U**m == S.zeros(m)
    assert bool(support) == (kind != "aggregate")
    print(f"{kind:10}  m={m} d={d} rank={U.rank()}  orders={orders}  "
          f"squares={squares}  support={support}")

def test_return_at_rational_point(kind):
    """Prescribe a self-adjoint L with positive block inverses.

    Q is then set by the Schur equation. This validates the algebra of the
    continued branch, independently of the stochastic sign conditions on Q.
    """
    U, D, _, c, P, phases, _ = model(kind)
    d, m = len(phases), U.rows
    nu = longest_run([len(ix) > 1 for ix in phases])
    I = S.eye(m)
    s = S.Integer(29)
    blocks = [selector(m, ix) for ix in phases]
    ephase = S.Matrix.hstack(*[a*S.ones(a.cols, 1) for a in blocks])
    Linv = (I + ephase * ephase.T * P) / s
    K = Linv*U
    Q = s*I - Linv.inv() - D*K
    assert Q.T*P == P*Q
    assert U + (Q-s*I)*K + D*K**2 == S.zeros(m)
    single = next(i for i, ix in enumerate(phases) if len(ix) == 1)
    i = single
    beta = S.zeros(d, m)
    beta[i, :] = ephase[:, i].T
    p = [None]*d
    for k in range(d):
        y = beta[i, :]*K
        p[i] = sum(y)
        j = (i+1) % d
        if j != single:
            beta[j, :] = y/p[i]
        assert y == p[i]*beta[j, :]
        i = j
    vec = P.inv()*beta.T*S.ones(d, 1)
    pmat = S.diag(*list(ephase*S.Matrix(p)))
    sharp = (I-c*pmat*K).inv() * s * Linv * vec
    g = beta*sharp
    W = S.diag(*list(sharp))*ephase*S.diag(*list(g)).inv()
    assert beta*W == S.eye(d)
    Y = S.zeros(d)
    for i in range(d):
        j = (i+1) % d
        Y[j, i] = c*p[i]*g[j]/g[i]
    proj = W*beta
    interior = K*(I-proj)
    assert beta*interior == S.zeros(d, m)
    assert interior**nu == S.zeros(m)
    returned = interior + W*Y.inv()*beta
    assert U + (Q-s*I)*returned + D*returned**2 == S.zeros(m)
    Tminus = returned*(I-returned).inv()
    for a in (nu, nu+1, nu+2):
        assert (-Tminus)**a == W*(S.eye(d)-Y)**(-a)*beta
    print(f"return {kind:10}  interior exponent={nu}  "
          "physical/returned quadratic and three powers passed")

def test_compression():
    cases = 0
    for d in range(2, 7):
        # The two arguments have different positive weights.
        # The exercise is an algebra test and does not need a rate fit.
        P = [Qrat(i+1, 3*d+2*i) for i in range(d)]
        Q = [Qrat(i+2, 5*d+i) for i in range(d)]
        shift = S.eye(d)[list(range(1, d))+[0], :]
        V = (S.eye(d)-S.diag(*P)*shift).inv()
        W = (S.eye(d)-S.diag(*Q)*shift).inv()
        for p in range(1, d+1):
            for support in combinations(range(d), p):
                indices = list(support)
                J = S.eye(d)[:, indices]
                L = S.eye(d)[[(i+1) % d for i in indices], :]
                v = [S.Integer((-1)**i*(i+2)) for i in indices]
                Lam = S.diag(*v)
                Gi = (Lam*L*V*J).inv()
                Hi = (Lam*L*W*J).inv()
                mixed = Gi*Lam*L*V*W*J*Hi
                same = Gi*Lam*L*V**2*J*Gi
                calc_inv, calc_mixed = S.zeros(p), S.zeros(p)
                calc_ratio = S.zeros(p)
                for k, i in enumerate(indices):
                    n = (k+1) % p
                    j = indices[n] if n else indices[n]+d
                    left = S.prod(P[a % d] for a in range(i+1, j))
                    calc_inv[n, k] += 1/(v[k]*left)
                    calc_inv[n, n] -= P[j % d]/v[n]
                    for a in range(i+1, j+1):
                        x = S.prod(P[b % d] for b in range(a, j))
                        y = S.prod(Q[b % d] for b in range(i+1, a))
                        calc_mixed[n, k] += 1/(v[k]*x*y)
                        z = S.prod(P[b % d] for b in range(i+1, a))
                        calc_ratio[k, k] += S.sympify(z)/(y*(j-i))
                assert Gi == calc_inv
                assert mixed == calc_mixed
                assert same.inv()*mixed == calc_ratio
                cases += 1
    print(f"compressed inverses and two-frequency segment profiles: {cases} supports")


def test_supports():
    count = aperiodic = 0
    for d in range(2, 13):
        for mask in range(1, 1 << d):
            supp = {i for i in range(d) if mask >> i & 1}
            indices = sorted(supp)
            p = len(indices)
            gaps = [indices[i]-indices[i-1] if i else indices[0]+d-indices[-1]
                    for i in range(p)]
            rotations = {tuple(gaps[i:]+gaps[:i]) for i in range(p)}
            periodic = any({(x+i) % d for x in supp} == supp for i in range(1, d))
            assert periodic == (len(rotations) != p)
            width = min(max((i-j) % d for i in supp)+1 for j in indices)
            assert width == d-max(gaps)+1
            # Distinct orders on the complementary interval at arbitrary
            # strictly positive orders, after rotating a largest gap.
            j = indices[gaps.index(max(gaps))]
            arc = sorted((i-j) % d for i in indices)
            assert arc[0] == 0 and arc[-1] == width-1
            orders = [1+(k*k+mask) % 5 for k in range(d)]
            lead = [min(sum(orders[i:t]) for i in arc)
                    for t in range(width-1, d)]
            assert len(set(lead)) == d-width+1
            count += 1
            aperiodic += int(not periodic)
    print(f"cyclic support and order tests: {count} supports, {aperiodic} aperiodic")


def main():
    print("Phase localization | exact finite checks | SymPy", S.__version__)
    if not __debug__:
        raise RuntimeError("Checks require assertions. Run Python without -O.")
    kinds = ("skip", "rank_two", "opposite", "aggregate", "pure", "irregular")
    for kind in kinds:
        test_localization(kind)
    for kind in kinds:
        test_return_at_rational_point(kind)
    test_compression()
    test_supports()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
