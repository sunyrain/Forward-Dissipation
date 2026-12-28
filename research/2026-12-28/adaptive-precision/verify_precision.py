"""Algebra and finite scale checks for Adaptive-Precision.tex.

Use Python 3.10+ and SymPy. No network, datasets, or random numbers.
All calculations use exact arithmetic. The finite tests do not prove
uniform inequalities or statistical claims.
"""
from fractions import Fraction as F
from itertools import product

import sympy as sp

R = sp.Rational
I = sp.eye(2)
one = sp.ones(2, 1)
alpha = sp.Matrix([[0, 1]])


def zero(expr):
    z = sp.cancel(expr)
    assert z == 0, z


def rates(p, u, g, e, a):
    P = sp.diag(g, p*u)
    U = sp.Matrix([[a, u], [e, a]])
    O = sp.Matrix([[0, p*u], [g, 0]])
    D = sp.Matrix([[a*p*p, e*p**3*u/g], [p*g, a*p*p]])
    Q = O - sp.diag(*list((U+D+O)*one))
    assert (P*U-D.T*P/p**2).applyfunc(sp.cancel).is_zero_matrix
    assert (P*Q-Q.T*P).applyfunc(sp.cancel).is_zero_matrix
    return U, Q, D


def slopes(p, u, g, h):
    c = p**2
    nu = -(1+p)*g
    v = 1/c
    de = -g*nu
    ltau = (c-h*p)*nu
    lv = (v-1)*ltau
    dp = -p*lv/2
    dl0 = -u*g*(1+2*c-p-h*(1+p))*nu
    F0 = -(u+g)*dp-(1+p**3*u/g)*de
    H0 = dl0-u*de*(2+p+2*c)-(1+p)*(u+g)
    return F0, H0, dp, de, ltau, lv, dl0, nu


def jets(p, u, g, h):
    u0 = (u+g)/2
    f0, g0 = slopes(p, u0, u0, h)[:2]
    C = u0*f0/(1+p)-g0
    f1, g1, dp, de, ltau, lv, dl0, nu = slopes(p, u, g, h)
    du = sp.cancel((u*f1-(1+p)*(g1+C))/((1+p)*(u-g)))
    dg = sp.cancel((f1-(1+p)*du)/(1+p))
    return dp, du, dg, de, ltau, lv, dl0+C, nu


def symbolic_checks():
    p, h, b, x, u, g, e, a, s = sp.symbols("p h b x u g e a s")
    U, Q, D = rates(p, u, g, e, a)
    G = U+Q+D
    m = (1+p)*(u+g)+e*(1+p**3*u/g)
    lam = u*g+u*e*(2+p+2*p**2)+a*m
    stationary = sp.Matrix([[G[1, 0], G[0, 1]]])
    zero(-sp.trace(G)-m)
    zero((stationary*(U-D)*one)[0]-(1-p*p)*lam)
    X = 1/x+p*p*x-1-p*p
    zero((U/x+Q+x*D-s*I).det()
         - (U.det()*X**2-(2*a*s+lam)*X+s*(s+m)))
    z = sp.Symbol("z")
    # Smooth realization across the point u=g.
    dp, du, dg, de, lt, lv, dl, nu = jets(p, b+z, b-z, h)
    for derivative in (du, dg):
        assert sp.denom(derivative).subs(z, 0) != 0
    zero((1+p)*(du+dg)+2*b*dp+de*(1+p**3*(b+z)/(b-z)))
    zero((b-z)*du+(b+z)*dg+(b+z)*de*(2+p+2*p**2)
         + 2*b*(1+p) - dl)
    # Slow pole condition X=h+c/h-1-c. Differentiate at opposite
    # endpoints, after dividing the difference by Delta nu.
    c = p*p
    Xp = h+c/h-1-c
    B = 1+2*c-p-h*(1+p)
    dh = -(1-h)*(c-h*p)
    dc = -(1-c)*(c-h*p)
    dXp = dh*(1-c/h**2)+dc*(1/h-1)
    zero(dXp-Xp*(Xp+B))
    # At r=0 the two pathwise changes of current have the stated slope.
    zero(-B.subs(h, 1)+(c-p)-(p-c))
    # Exact difference of two posteriors for the SAME kernel and
    # the log-odds derivative in Section 13.
    A, B, C, D, w = sp.symbols("A B C D w")

    def den(z):
        return (A+B)*z+(C+D)*(1-z)

    def post(z):
        return (A*z+C*(1-z))/den(z)

    zero((post(x)-post(z))*den(x)*den(z)-(x-z)*(A*D-B*C))
    odds = post(w/(1+w))/(1-post(w/(1+w)))
    zero(w*sp.diff(odds, w)/odds-w*A/(w*A+C)+w*B/(w*B+D))
    # High-frequency test and Gaussian differentiation.
    f3 = sp.log(1+3*x)-3*sp.log(1+2*x)+3*sp.log(1+x)
    zero(sp.diff(f3, x)-6*x**2/((1+x)*(1+2*x)*(1+3*x)))
    d, rho, k, q = sp.symbols("d rho k q")
    zero((-d+(k-2)*rho*d*d)*(1+rho*d)+d
         -(k-3)*rho*d*d-(k-2)*rho*rho*d**3)
    # Exact residual after removing the Gaussian factor at x<0.
    zero(((x+rho+q*z)**2-(x+rho)**2)/2
         -(x+rho)*q*z-(q*z)**2/2)
    return 12

def physical_kernel_derivative(K, s, base, tangent):
    """Solve both columns independently using the triangular endpoint."""
    U, Q, D = base
    dU, dQ, dD = tangent
    assert (U+(Q-s*I)*K+D*K*K).is_zero_matrix
    rhs = dU+dQ*K+dD*K*K
    left = Q-s*I+D*K
    y = -left.inv()*rhs[:, 0]
    z = -(left+D*K[1, 1]).inv()*(rhs[:, 1]+D*y*K[0, 1])
    Y = y.row_join(z)
    assert (left*Y+D*Y*K+rhs).is_zero_matrix
    return Y


def endpoint(p, u, g, h, s, root):
    """Directly differentiate physical matrices with both added diagonals."""
    dp, du, dg, de, lt, lv, dl, nu = jets(p, u, g, h)
    assert de > 0
    base = rates(p, u, g, 0, 0)
    t = sp.Symbol("t")
    varying = rates(p+dp*t, u+du*t, g+dg*t, de*t, t)
    tangent = [A.diff(t).subs(t, 0) for A in varying]
    assert sp.trace(sum(tangent, sp.zeros(2))) == 0
    K0 = one*alpha
    dK0 = physical_kernel_derivative(K0, 0, base, tangent)
    da = alpha*dK0
    assert da*one == sp.zeros(1)
    assert sp.trace(dK0) == nu
    K = sp.Matrix([[0, u*(1+p*root)/(s+(1+p)*u)], [0, root]])
    dK = physical_kernel_derivative(K, s, base, tangent)
    inv = (I-h*K).inv()
    H = K*inv
    dH = lt*H+inv*(dK-(1-h)*lt*K*K)*inv
    A = (alpha*H*one)[0]
    dA = ((da*H+alpha*dH)*one)[0]
    drho = ((da*base[0]+alpha*tangent[0])*one)[0]/(u*g)
    dbstar = -(u+g)*nu/(u*g)
    # Covariance with two infinite frequencies.
    pair_derivative = ((da*base[0]*(I-K0)*base[0]
                        +alpha*tangent[0]*(I-K0)*base[0]
                        -alpha*base[0]*one*da*base[0]
                        +alpha*base[0]*(I-K0)*tangent[0])*one)[0]
    assert pair_derivative == -u*g*nu
    return A, dA/A-s*drho, drho-dbstar, drho, lt, lv, dl


def paired_checks():
    count = 0
    for p, s, z in ((R(1, 2), R(1), R(1, 4)),
                    (R(2, 3), R(3, 2), R(1, 8)),
                    (R(3, 5), R(1, 3), R(1, 6))):
        X = 1/z+p*p*z-1-p*p
        center_u = s*(1+p)/X
        # Solve for g, including nearly coincident u and g by choosing
        # a rational point on X when the endpoint itself is symmetric.
        u = R(1)
        g = s*(s+(1+p)*u)/(u*X-s*(1+p))
        assert u > center_u and g > 0 and u != g
        for h, root in product((R(1), R(99, 100)), (z, 1/(p*p*z))):
            f = endpoint(p, u, g, h, s, root)
            b = endpoint(p, g, u, h, s, root)
            assert f[:3] == b[:3]
            assert all(x != y for x, y in zip(f[3:6], b[3:6]))
            count += 1
    # At u=g=1 use s=w+p/w-1-p, z=w^-2, then perturb u by a
    # rational amount, solving for g to stay on the same root.
    p, w, h = R(2, 3), R(2), R(99, 100)
    z = 1/w**2
    s = w+p/w-1-p
    X = 1/z+p*p*z-1-p*p
    for delta in (R(1, 10), R(1, 2**30), R(1, 2**100)):
        u = 1+delta
        g = s*(s+(1+p)*u)/(u*X-s*(1+p))
        assert g > 0 and abs(g-u) < 3*delta
        f = endpoint(p, u, g, h, s, z)
        b = endpoint(p, g, u, h, s, z)
        assert f[:3] == b[:3]
        assert all(x != y for x, y in zip(f[3:6], b[3:6]))
        count += 1
    return count

def powers():
    """Test dyadic counterparts of every regime, with exact fractions.

    1+log_2 replaces 1+log. The upper bound on the separation uses
    c6=1. The two contributions to epsilon are checked separately, with
    c4=1, before imposing the small constants in the proof.
    """
    scales = cases = restricted = 0
    branches = set()
    for E, d in product((6, 18, 60), (3, 6, 18, 60, 300, 1200)):
        r, delta = F(1, 2**E), F(1, 2**d)
        R0, n = 1+E, 2**(2*d)
        N = n*2**E
        for b in sorted({0, 3, d//12*3, d//6*3, max(d-3, 0)}):
            if b >= d:
                continue
            q, L = F(1, 2**b), 1+b
            c = 2*(d-b)
            cubic = F(1, 2**((2*d+4*b)//3))
            assert cubic**3 == delta**2*q**4
            # A=0 and budgets below, at, and above n q^2 and n.
            budgets = {0, 1, 2**(c//4*2), 2**(c-2), 2**c,
                       2**(c+2), 2**(2*d-2), n, 4*n}
            for A in sorted(budgets):
                assert A < N
                D = F(0)
                Q = 0
                if A:
                    a = A.bit_length()-1
                    assert a % 2 == 0 and 2**a == A
                    J = 1+min(b, max(0, (a-c)//2))
                    U = 1+max(0, c-a)
                    K = min(L, R0+J+U)
                    Q = min(n, A/q**2)*J*U
                    D = r*Q*K/n
                    assert F(A, N)*r*L*L <= D
                    assert D <= r*L*L
                    T = 2**max(1, K//32)
                    assert (q*T)**4 <= 16
                    if a >= c:
                        branches.add("moderate")
                        assert U == 1 and D == r*J*K
                        h = q*2**(J-1)
                        S = 2**max(1, J//32)/h
                        assert (q*S*T)**4*min(1, D) <= 256
                        assert n*q*q*D <= A
                        if A >= n:
                            assert K == J == L
                            assert D == r*L*L
                    else:
                        branches.add("rare")
                        assert J == 1 and D == r*U*K/2**(U-1)
                        # (4+sqrt(U)/10)^2 <= 32+U/50.
                        l2 = 32+F(U, 50)
                        assert min(1, D)*l2*l2*T**4 <= 2**16
                    if L > 10*K:
                        restricted += 1
                        branches.add("capped")
                        assert A < n and K == R0+J+U
                        assert D >= F(1, 2**(R0+U))
                        assert A*L/q+A*L**2 <= Q*K
                else:
                    branches.add("zero")
                scales += 1
                if D >= 1:
                    branches.add("ordinary")
                    continue
                common = [delta, cubic, F(1, 2**(d+E//2)*r**2*L)]
                if D:
                    common.append(1/(n*D))
                for M, root in product((0, 1, n), (0, 1, 2**(d-b), None)):
                    # root is sqrt(L_0), None means supplied variance.
                    costs = list(common)
                    if M:
                        costs.append(q*q/M)
                    if root == 0:
                        k = 3
                        t2 = rate = min(costs)
                    else:
                        ref = F(0) if root is None else q*q/root
                        k = 2 if ref <= delta*q else 3
                        t2 = min(min(costs), max(delta*q, ref))
                        rate = min(min(costs), delta*q+ref)
                    assert t2 <= rate <= 2*t2 and t2 <= q*q
                    assert n*t2*t2 <= 1 and n*t2**k <= q**(2*k-2)
                    assert n*r**3*L*L*t2*t2 <= 1
                    assert n*D*t2 <= 1 and M*t2 <= q*q
                    if k == 3:
                        assert root is not None and root*t2 <= q*q
                        assert root**2*D**2*t2 <= q*q
                    assert n*t2*(q*D)**2 <= 1
                    assert n*t2*D**(2*k-2) <= 1
                    assert n*r**3*L*L*t2*(q*D)**2 <= 1
                    cases += 1
    assert branches == {"zero", "moderate", "rare", "ordinary", "capped"}
    return scales, restricted, cases


def bit_checks():
    """Exact full-rank test of every pair of labels through six bits."""
    def binary_rank(rows):
        basis = {}
        for x in rows:
            while x:
                top = x.bit_length()-1
                if top in basis:
                    x ^= basis[top]
                else:
                    basis[top] = x
                    break
        return len(basis)

    count = 0
    for m in range(1, 7):
        k = 3*m
        # Binary row for T_0,...,T_{m+k-2},V_0,...,V_{k-1}.
        def rows(j):
            return [(j << a) | (1 << (m+k-1+a)) for a in range(k)]

        for j in range(2**m):
            for h in range(j):
                assert binary_rank(rows(j)+rows(h)) == 2*k
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print("Exact algebraic identities:", symbolic_checks())
    print("Direct physical first-variation comparisons:", paired_checks())
    ngrid, ncap, ntests = powers()
    print("Exact dyadic scale and budget tests:", ngrid)
    print("Of these, L > 10 K:", ncap)
    print("Separation and calibration tests when D_A < 1:", ntests)
    print("Pairs of labels with full binary rank:", bit_checks())
    print("PASS. The finite checks do not prove the analytic estimates.")
