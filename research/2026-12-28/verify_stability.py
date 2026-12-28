"""Exact finite checks for Lipschitz-Recovery.tex (requires SymPy).

All matrices in these tests are over the rationals. The analytic proof of
uniformity is in the text. Run with assertions enabled and no input files.
"""
from sympy import Matrix, Rational as F, eye, zeros, ones, symbols, diag
from sympy import Poly, expand, cancel, resultant

if not __debug__:
    raise RuntimeError("run with assertions enabled")

u, s, z = symbols("u s z")


def cycle(m, c, v, frequency=F(1, 4)):
    """Make a periodic entrance chain with a prescribed discounted solution."""
    h = Matrix([F(12 + i, 12) for i in range(m)])
    x = [c*h[i]/h[(i+1) % m] for i in range(m)]
    assert all(0 < t < 1 for t in x)
    shift = zeros(m)
    for i in range(m):
        shift[i, (i+1) % m] = 1
    # a[i] = x[i] * (frequency + a[i-1]/v), including the wrap.
    a = (eye(m)-diag(*x)*shift.T/v).inv()*Matrix(x)*frequency
    U = diag(*[a[i]/(1-x[i]) for i in range(m)])*shift
    D = U.T/v
    Q = -diag(*list((U+D)*ones(m, 1)))
    G = U+Q+D
    assert G*ones(m, 1) == zeros(m, 1)
    pi = G.T.nullspace()[0]
    pi = pi/sum(pi)
    j = (pi.T*(U-D)*ones(m, 1))[0]
    assert j > 0
    K = diag(*x)*shift
    for t, A in [(frequency, K), (0, shift)]:
        assert U+(Q-t*eye(m))*A+D*A**2 == zeros(m)
    assert K*h == c*h
    assert (U/c+Q+c*D)*h == frequency*h
    return U, Q, D, K, shift, h, j


def observed(m, c, v, tau, b, sigma):
    U, Q, D, K, shift, h, j = cycle(m, c, v)
    alpha = ones(1, m)/m
    eta = b*sigma*tau
    assert 0 < eta <= 1
    H = b*tau*K*(eye(m)-(1-eta)*K).inv()
    rho = 1/(sigma+(1/c-1)/(b*tau))
    assert H*h == rho*h
    P = eta*shift*(eye(m)-(1-eta)*shift).inv()
    assert alpha*P == alpha
    projection = ones(m, 1)*alpha
    # Test the inverse only on the centred subspace.
    solution = (eye(m)-(1-eta)*shift)*(eye(m)-shift+projection).inv()
    assert (eye(m)-P)*solution == eye(m)-projection
    A = eye(m)-z*H
    den = Poly(A.det(), z)
    num = Poly((alpha*A.adjugate()*ones(m, 1))[0], z)
    assert den.eval(1/rho) == 0
    assert den.diff().eval(1/rho) != 0 and num.eval(1/rho) != 0
    print("states", m, "retention", eta, "rho", rho, "base drift", j)
    return H, den, num, rho


def pole_check(M, first, second):
    difference = 0
    for sign, (H, _, _, _) in [(1, first), (-1, second)]:
        h = ones(H.rows, 1)
        for k in range(1, 2*M):
            h = H*h
            difference += sign*z**k*sum(h)/H.rows
    _, den, num, rho = first
    _, e, q, r = second
    P = Poly(difference*den.as_expr()*e.as_expr(), z)
    target = num*e-q*den
    assert target.degree() < 2*M
    assert all(P.nth(i) == target.nth(i) for i in range(2*M))
    assert (rho == r) == (target.eval(1/rho) == 0)
    print("blocks", 2*M-1, "cross numerator degree", target.degree())


def curve(m, tau, v):
    U, Q, D = cycle(m, F(1, 2), v)[:3]
    w = 1+tau*u
    A = Poly(expand((w**2*U+w*(Q-s*eye(m))+D).det()), s)
    assert A.degree() == m
    for j in range(m+1):
        p = Poly(A.nth(j), u)
        assert p.degree() <= 2*m-j
        assert p.rem(Poly(w**j, u)).is_zero
    x = -(1-1/v)/tau
    assert A.nth(0).subs(u, 0) == A.nth(0).subs(u, x) == 0
    dz = -A.nth(0).diff(u)/A.nth(1)
    assert dz.subs(u, x)/dz.subs(u, 0) == -v
    return A.as_expr()


def degrees(m, n):
    A = curve(m, F(1), F(3))
    for tau in [F(1), F(2)]:
        B = curve(n, tau, F(5)).subs(s, s-7)
        R = Poly(resultant(A, B, s), u)
        assert R.eval(0) != 0 and R.degree() <= 3*m*n
        if tau == 1:
            R = R.exquo(Poly((1+u)**(m*n), u))
            assert R.degree() <= 2*m*n
        print("sizes", m, n, "second tau", tau, "reduced degree", R.degree())


def scalar(a, d, tau):
    # F=a*u + d*u^2/(1+tau*u). The inverse at frequency b/2
    # through third order suffices to distinguish both regimes.
    V = d/tau**2
    U = V+a/tau
    w = 1+tau*u
    F0 = cancel((w-1)*U+(1/w-1)*V)
    assert cancel(F0-a*u-d*u**2/w) == 0
    t = s/a-d*s**2/a**3+(2*d**2/a**5+d*tau/a**4)*s**3
    assert Poly(cancel(F0.subs(u, t)-s).as_numer_denom()[0], s).as_expr().expand().series(s, 0, 4).removeO() == 0
    return ((1+t.subs(s, z/2)/z)**-1).series(z, 0, 3).removeO()


if __name__ == "__main__":
    primary = observed(3, F(1, 2), F(3), F(1), F(1, 2), F(1, 4))
    alternate = observed(4, F(1, 3), F(5), F(2), F(1, 2), F(1, 4))
    pole_check(4, primary, alternate)
    distinct = observed(4, F(2, 5), F(5), F(2), F(1, 2), F(1, 4))
    assert distinct[3] != primary[3] == alternate[3]
    pole_check(4, primary, distinct)
    observed(5, F(1, 2), F(3), F(1), F(1), F(1))
    for sizes in [(1, 1), (2, 3), (3, 3)]:
        degrees(*sizes)
    base = scalar(F(1), F(1), F(1))
    for cal, other in [(True, scalar(F(1), F(2), F(1))),
                       (False, scalar(F(1), F(1), F(2)))]:
        d = Poly(base-other, z)
        assert d.nth(0) == 0
        assert (d.nth(1) != 0) == cal and d.nth(2) != 0
        print("calibrated", cal, "first terms in b", d.as_expr().subs(z, symbols("b")))
    print("PASS")
