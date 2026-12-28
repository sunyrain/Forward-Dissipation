"""Exact checks for Sparse-Jumps.tex.

Two independent calculations are used. SymPy rational functions in z verify
the first-order identity for the entire fast-time transform. Matrices over
Q(sqrt(17)) then give second-order coefficients at three rational nodes.
NumPy supplies matrix containers only. There are no floating calculations
in the assertions.
"""
import numpy as np
import sympy as S
from sympy import Matrix as M, Rational as R, sqrt

# Entrance coordinates, e=(1,1), alpha=(1,0) at t=0.
B = sqrt(17)
v = R(9)
C0 = [R(20, 9), R(16, 9)]
c0 = [R(2), R(4, 3)]
h0 = [(B-3)/2, R(3, 4)]
l0 = [C0[i]-c0[i] for i in range(2)]
dtau = [1, 0]
dv = [72, 0]
ds = [[-(503+121*B)/4, -(4777+1135*B)/8, (2761+671*B)/8,
       (28961+7031*B)/72],
      [-(225+55*B)/2, 1575+385*B, (225+55*B)/2, -(975+715*B/3)]]


def build(v, u, c, d, l, h):
    U = M([[u, 0], [c, d]])
    D = M([[u, h*c], [0, d]])/v
    Q = M([[-u*(1+1/v)-h*(l+c/v), h*l], [l, -d*(1+1/v)-c-l]])
    return U, D, Q


def raw(i, t):
    du, dc, dd, dl = ds[i]
    return build(v+t*dv[i], 1+t*du, c0[i]+t*dc,
                 t*dd, l0[i]+t*dl, h0[i])


def check_rates(i):
    t = S.symbols('t')
    U, D, Q = raw(i, t)
    P = S.diag(1, h0[i])
    assert (P*U-(v+t*dv[i])*D.T*P).applyfunc(S.cancel) == S.zeros(2)
    assert (P*Q-Q.T*P).applyfunc(S.cancel) == S.zeros(2)
    assert ((U+D+Q)*M([1, 1])).applyfunc(S.cancel) == S.zeros(2, 1)
    # Physical positivity at t=0 suffices on some closed interval. The
    # following rotation precedes the final positive diagonal similarity.
    T = M([[10, -1], [1, 10]])/sqrt(101)
    X = S.diag(1, sqrt(h0[i]))
    assert all(y.is_positive for y in (T*X*M([1, 1])).applyfunc(S.simplify))
    for j, A in enumerate((U, D, Q)):
        Z = (T*X*A.subs(t, 0)*X.inv()*T.T).applyfunc(S.simplify)
        entries = list(Z) if j != 2 else [Z[0, 1], Z[1, 0]]
        assert all(y.is_positive for y in entries)
    assert U.subs(t, 0).rank() == 1
    assert U.det().diff(t).subs(t, 0).is_positive
    print("PASS path", i+1, "balance, generator, physical positivity, rank change")


def fc(x):
    return S.factor(S.cancel(x, extension=B), extension=B)


def mc(X):
    return X.applyfunc(fc)


def solve(A, b):
    return mc(A.adjugate()*b/fc(A.det()))


def whole_transform(i):
    t, z = S.symbols("t z")
    s = (1-z)*(9-z)/(9*z)
    I, E, a0 = S.eye(2), M([1, 1]), M([[1, 0]])
    matrices = raw(i, t)
    U, D, Q = [mc(A.subs(t, 0)) for A in matrices]
    U1, D1, Q1 = [mc(A.diff(t).subs(t, 0)) for A in matrices]
    y = (c0[i]+l0[i]*z)/(s+C0[i])
    K = M([[z, 0], [y, 0]])
    assert mc(U+(Q-s*I)*K+D*K*K) == S.zeros(2)
    assert mc(K.subs(z, 1)) == E*a0
    L = mc(s*I-Q-D*K)
    X2 = solve(L, U1[:, 1])
    X1 = solve(mc(L-z*D), mc((U1+Q1*K+D1*K*K)[:, 0]+D*X2*y))
    X = M.hstack(X1, X2)
    alpha1 = X2[0].subs(z, 1)*M([[-1, 1]])
    R0 = M([[1/(1-z), 0], [y/(1-z), 1]])
    value = dtau[i]*z/(1-z)+(alpha1*K*R0*E)[0]+(a0*R0*X*R0*E)[0]
    wanted = (45+11*B)/8*z*(z-9)*(3*z-19)/((z*z-9)*(z+1))
    assert fc(value-wanted) == 0
    print("PASS path", i+1, "Riccati solution and first derivative for symbolic z")

# Second calculation in the exact algebraic number field.
F = S.QQ.algebraic_field(B)
f = lambda x: F.from_sympy(S.sympify(x))
arr = lambda x: np.array(x, dtype=object)
I2 = arr([[F(1), F(0)], [F(0), F(1)]])
e = arr([F(1), F(1)])
a = arr([F(1), F(0)])


def inv(A):
    det = A[0,0]*A[1,1]-A[0,1]*A[1,0]
    return arr([[A[1,1], -A[0,1]], [-A[1,0], A[0,0]]])/det


def scaled_coefficients(i):
    t = S.symbols('t')
    U, D, Q = raw(i, t)
    G = U+D+Q
    pi = M([[G[1,0], G[0,1]]])/(G[1,0]+G[0,1])
    j = (pi*(U-D)*M([1,1]))[0]
    scale = S.cancel(R(8,9)/((1+t*dtau[i])*j), extension=B)
    assert S.simplify(scale.subs(t,0)-1)==0
    assert S.simplify(scale.diff(t).subs(t,0))==0
    g2 = f(S.cancel(scale.diff(t,2).subs(t,0)/2,extension=B))
    def coeffs(A):
        def field_matrix(X):
            return arr([[f(z0) for z0 in row] for row in X.tolist()])
        A0 = field_matrix(A.subs(t,0))
        A1 = field_matrix(A.diff(t).subs(t,0))
        A2 = field_matrix(A.diff(t,2).subs(t,0)/2) + A0*g2
        return A0, A1, A2
    print('PASS path', i+1, 'time normalization g(0)=1, g\'(0)=0')
    return [coeffs(B0) for B0 in (U,D,Q)]


def passage(i, rates, z):
    s = (1-z)*(9-z)/(9*z)
    y = (f(c0[i])+f(l0[i])*z)/(s+f(C0[i]))
    K = arr([[z, F(0)], [y, F(0)]])
    (U,U1,U2), (D,D1,D2), (Q,Q1,Q2) = rates
    L = I2*s-Q-D@K
    def solve(W):
        x2 = inv(L) @ W[:,1]
        x1 = inv(L-D*z) @ (W[:,0]+(D@x2)*y)
        X = np.column_stack((x1,x2))
        assert all(u==F(0) for u in (L@X-D@X@K-W).flat)
        return X
    X = solve(U1+Q1@K+D1@K@K)
    Y = solve(U2+Q2@K+Q1@X+D2@K@K+D1@(X@K+K@X)+D@X@X)
    return K, X, Y


def node(i, rates, z):
    _, X0, Y0 = passage(i, rates, F(1))
    w1 = X0[0,1]
    w2 = Y0[0,1]-w1*(X0[0,1]-X0[1,1])
    a1, a2 = arr([-w1,w1]), arr([-w2,w2])
    K, X, Y = passage(i, rates, z)
    R0 = inv(I2-K)
    H0 = R0-I2
    H1 = R0@X@R0+H0*dtau[i]
    H2 = R0@Y@R0+R0@X@R0@X@R0+(R0@X@R0)*dtau[i]
    B1 = (a1@H0@H0+a@H1@H0+a@H0@H1)@e
    A1 = (a1@H0+a@H1)@e
    A2 = (a2@H0+a1@H1+a@H2)@e
    assert A1==(F(45)+11*f(B))/8*z*(z-9)*(3*z-19)/((z*z-9)*(z+1))
    return A1, A2, B1

def reduce_101(x):
    out = 0
    for c in x.to_list():
        out = (44*out + int(c.numerator)*pow(int(c.denominator), -1, 101))%101
    return out


def certificate():
    rates = [scaled_coefficients(i) for i in (0, 1)]
    rows = []
    for j in (2, 3, 4):
        a1, a2, b1 = node(0, rates[0], F(1)/j)
        d1, d2, c1 = node(1, rates[1], F(1)/j)
        assert a1 == d1
        rows.append([a1, a2-d2, c1-b1])
    exact = M([[F.to_sympy(x) for x in row] for row in rows])
    small = M([[reduce_101(x) for x in row] for row in rows])
    assert 44*44 % 101 == 17
    assert exact.det().expand() != 0
    assert small == M([[84,75,35], [79,2,67], [14,72,24]])
    assert small.det() % 101 == 89
    assert reduce_101(f(exact.det())) == 89
    assert small[0,0]*small[0,2] % 101 != 0
    print("PASS three-node certificate in Q(sqrt(17))")
    print("matrix reduced modulo 101 at sqrt(17) -> 44")
    for row in small.tolist():
        print(*row)
    print("determinant modulo 101 =", small.det() % 101)
    print("first mixed coefficient =", exact[0,2])


def check_selection():
    s, t = S.symbols("s t")
    total = 0
    for i in range(2):
        U, D, Q = raw(i, t)
        lam = -S.trace(U+D+Q)
        assert fc(lam.diff(t).subs(t, 0)) == 0
        la = fc(lam.subs(t, 0))
        weight = (-1)**i*ds[i][2]*h0[i]*l0[i]/la
        if i == 0:
            assert fc(weight-(143+33*B)/8) == 0
        c = c0[i]
        poly = s**2+s*(R(8,9)+10*c/9)+64*c/81
        total += weight*poly/((s+la)*(s+C0[i]))
    assert fc(total-1) == 0
    print("PASS hidden rates and signed cancellation in Section 14")


if __name__ == "__main__":
    check_selection()
    for i in range(2):
        check_rates(i)
        whole_transform(i)
    certificate()
