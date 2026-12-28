"""Exact algebra for Sparse-Two-State.tex. Run with Python 3 and SymPy.

These checks exercise finite identities, not the analytic or statistical theorems.
"""
from sympy import Matrix, Rational as R, Symbol, cancel, diag, eye, symbols, zeros


def check(a, b=0):
    if hasattr(a, "shape"):
        diff = a - (zeros(*a.shape) if b == 0 else b)
        for item in diff:
            check(item)
    else:
        assert cancel(a - b) == 0, a - b


def symbolic():
    u, w, d, z, b, x, c, y, l, f, h, v = symbols("u w d z b x c y l f h v")
    U, D = Matrix([[u, b], [c, d]]), Matrix([[w, x], [y, z]])
    Q = Matrix([[-u-w, l], [-c-y, f]])
    U2, D2 = Q*U + h*U**2, Q*D + D**2/h
    for T, T2, h0 in ((U, U2, h), (D, D2, 1/h)):
        a, b0, c0, d0 = list(T)
        check(T2[0, 0], -(u+w)*a + l*c0 + h0*(a**2+b0*c0))
        check(T2[0, 1], (h0*a-u-w)*b0 + (l+h0*b0)*d0)
        check(T2[1, 0], -(c+y)*a + (f+h0*a+h0*d0)*c0)
    mu = Symbol("mu")
    jac = Matrix([[h-1/mu, -mu], [-1/mu, 1/h-mu]])
    check(jac.det(), (h-1/mu)*(1/h-mu)-1)
    check(jac.det().subs(mu, -1), h+1+1/h)
    p, q = symbols("p q")
    P = Matrix([[1, p], [p, q]])
    D = (P.inv()*U.T*P/v).applyfunc(cancel)
    w, x, y, z = list(D)
    T = u-v*z
    check(T, v*w-d)
    check((u-v*w)*(d-v*w), b*c-v**2*x*y)
    check(b, v*q*y+p*T)
    check(x, (q*c+p*T)/v)
    l = -q*(c+y)-p*(u+w+f)
    Q = Matrix([[-u-w, l], [-c-y, f]])
    check(P*Q, Q.T*P)
    check(l+b/mu+mu*x, q*(-c-y+v*y/mu+mu*c/v)
          - p*(u+w+f-T*(1/mu+mu/v)))
    print("PASS exact high-frequency and local-balance identities")

    a, b, c, r1, r2 = symbols("a b c r1 r2")
    S = Matrix([[a, b], [b, c]])
    Z = S*diag(r1, r2)*S.inv()
    check(a*Z[1, 0], -c*Z[0, 1])
    check((Z[0, 0]-r1)*(Z[0, 0]-r2), -Z[0, 1]*Z[1, 0])
    W = Matrix([[a, b], [b, c]])
    K = diag(1, mu)
    S = Matrix(2, 2, lambda i, j: W[i, j]/(1-K[i, i]*K[j, j]/v))
    check(S-K*S*K/v, W)
    print("PASS exact switched eigenbasis and bilinear correction")

    m, k, t1, t2 = symbols("m k t1 t2")
    def branch(rho, t):
        # Same left eigenrow (1,k), same action on its kernel.
        return m*eye(2)+(rho-m)*Matrix([1-k*t, t])*Matrix([[1, k]])
    H = [branch(r1, t1), branch(r2, t2)]
    for i, rho in enumerate((r1, r2)):
        check(((H[0]-H[1])*H[i])[0, 0], rho*(H[0]-H[1])[0, 0])
    # Inserting B_{ij}=A_i A_j (1+q_{ij}) into the reciprocal.
    A, B, C, R1, R2 = symbols("A B C R1 R2")
    check((A-B)/(R1-R2),
          (1/B-1/A)/C / ((R1/(A*C))/B-(R2/(B*C))/A))
    r, tau, j, s = symbols("r tau j s")
    zz = 1-s/j
    for root, val, slope in ((zz, r, 1/(tau*j)),
                             (v/zz, r-(1-1/v)/tau, -1/(v*tau*j))):
        rec = (1/root-1+r*tau)/tau
        check(rec.subs(s, 0), val)
        check(rec.diff(s).subs(s, 0), slope)
    print("PASS exact common-eigenrow inversion and opposite slopes")

def rational_case(name, K, L, P, v, h, expect=None):
    # Parametrize by K0 and L0, then certify every physical constraint.
    one = Matrix([1, 1])
    assert P.is_diagonal() and P.trace() == 1 and min(P[0, 0], P[1, 1]) > 0
    check(P*L, L.T*P)
    assert (P*L).is_positive_definite
    U = L*K
    D = P.inv()*U.T*P/v
    Q = -L-D*K
    G = U+Q+D
    check(K*one, one)
    check(U+Q*K+D*K**2)
    check(P*U, v*D.T*P)
    check(P*Q, Q.T*P)
    check(G*one)
    assert v > 1 and h*v > 1
    assert min(K) >= 0 and min(U) >= 0 and min(D) >= 0
    assert min(Q[0, 1], Q[1, 0]) >= 0 and min(G[0, 1], G[1, 0]) > 0
    def row(X):
        return Matrix([[X[1, 0], X[0, 1]]])/(X[0, 1]+X[1, 0])
    alpha, pi = row(K), row(G)
    j = (pi*(U-D)*one)[0]
    check(pi*G)
    check(alpha*K, alpha)
    assert j > 0
    V = Matrix.hstack(one, Matrix([2*alpha[1], -2*alpha[0]]))
    K, L, U, D, Q = [V.inv()*X*V for X in (K, L, U, D, Q)]
    P = V.T*P*V
    mu = K[1, 1]
    check(K, diag(1, mu))
    check(alpha*V, Matrix([[1, 0]]))
    u, b, c, d = list(U)
    w, x, y, z = list(D)
    ell, F = Q[0, 1], Q[1, 1]
    check(ell, -b/mu-mu*x)
    T = u-v*z
    assert u+w+F-T*(1/mu+mu/v) > 0
    if expect == "U":
        check(ell+h*b)
        assert ell+x/h != 0 and c*y != 0
    elif expect == "D":
        check(ell+x/h)
        assert ell+h*b != 0 and c*y != 0
    elif expect == "both":
        assert (ell+x/h)*(ell+h*b) != 0
    elif expect == "homogeneous":
        check(b**2+x**2+c**2+y**2)
    W = (P*L).inv()
    check(L.inv()*D, W*K.T*W.inv()/v)
    S = Matrix(2, 2, lambda i, j: W[i, j]/(1-K[i, i]*K[j, j]/v))
    assert S.is_positive_definite
    Kstar = S*diag(v, v/mu)*S.inv()
    check(U+Q*Kstar+D*Kstar**2)
    J = Kstar.inv()
    check(D+Q*J+U*J**2)
    assert min(V*J*V.inv()) >= 0
    H = Kstar*(eye(2)-h*Kstar).inv()
    check(H, (J-h*eye(2)).inv())
    check(S[0, 0]*H[1, 0], -S[1, 1]*H[0, 1])
    print(f"PASS {name}: mu={mu}, j={j}, v={v}, h={h}")


def physical():
    K = Matrix([[0, 1], [1, 0]])
    h = R(9, 10)
    v, p_ratio = R(4), R(5, 4)
    P = diag(p_ratio, 1)/(1+p_ratio)
    for k, name in ((1+h, "U"), (h/(1+h), "D")):
        u1 = (v*k-1/p_ratio)/(v*k-p_ratio)
        rational_case("alternating zero "+name, K, diag(u1, 1), P, v, h, name)
    rational_case("alternating generic", K, diag(2, 1), P, v, R(1), "both")
    rational_case("alternating constant row sums", K, eye(2), eye(2)/2,
                  v, R(1), "homogeneous")
    for t in (R(1, 50), R(1, 50000)):
        K = Matrix([[t, 1-t], [1-2*t, 2*t]])
        L = Matrix([[2, -t], [-t, 1]])
        rational_case("broken alternation", K, L, eye(2)/2, R(5), h)
        K = Matrix([[2*t, 1-2*t], [1-3*t, 3*t]])
        L = Matrix([[1, -t], [-t, 1]])
        rational_case("broken homogeneous", K, L, eye(2)/2, R(7), h)


def alternating_product():
    from sympy import expand
    X, Y, h, S, a, b, p = symbols("X Y h S a b p")
    d = S**2-(a+b)**2
    L, T = X*S-a*(a+b), Y*S-b*(a+b)
    U, W, R0 = X**2-a**2, Y**2-b**2, d-2*(X*Y-a*b)
    check((L+T*p)/d, ((X+a+(Y+b)*p)/(S+a+b)
                    + (X-a+(Y-b)*p)/(S-a-b))/2)
    check(R0, U+W+S**2-(X+Y)**2)
    N = W*L**2 + R0*L*(T+h*d) + U*(T+h*d)**2
    D = W*(d+h*L)**2 + R0*(d+h*L)*h*T + U*(h*T)**2
    check(expand(N).coeff(S, 5), h*X)
    check(expand(D).coeff(S, 5), h*Y)
    product = expand(Y*N-X*D)
    check(product.subs({a: 0, b: 0}))
    mat = Matrix(3, 3, lambda i, j: product.coeff(S, i+2).coeff(a, 2-j).coeff(b, j))
    det = X*Y*(h+1)**2*(X*h**2-Y)*(X**3*h**2 + X**2*Y*(2*h+1)**2
                                      - X*Y**2*(h+2)**2 - Y**3)
    check(mat.det(), det)
    print("PASS exact alternating product, rank-three coefficient map and determinant")


if __name__ == "__main__":
    alternating_product()
    symbolic()
    physical()
