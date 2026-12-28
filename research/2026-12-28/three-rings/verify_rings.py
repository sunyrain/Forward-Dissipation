"""Exact finite checks for Three-Rings.tex. Python 3 with SymPy."""
from __future__ import annotations

import sys
import sympy as s


def zero(label, expr):
    reduced = s.factor(expr)
    if reduced != 0:
        raise ArithmeticError(f"{label} failed with discrepancy {reduced}")


S = s.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
e = s.ones(3, 1)


def check_curve():
    r, x, c = s.symbols("s x c")
    a, b, q = [s.symbols(f"{name}0:3") for name in ("a", "b", "q")]
    u, d = s.diag(*a) * S, s.diag(*b) * S.T
    z = [r - val for val in q]
    A, B = s.prod(a), s.prod(b)
    P = s.prod(z) - sum(a[i] * b[(i+1) % 3] * z[(i+2) % 3] for i in range(3))
    det = (s.diag(*z) - u/x - x*d).det()
    zero("pencil", det - (P - A/x**3 - B*x**3))
    F = [z[i]*z[i-1] - b[i]*a[i-1] for i in range(3)]
    W = [a[i]*z[i-1] + b[i]*b[i-1]*c for i in range(3)]
    R = B*c**2 - P*c + A
    for i in range(3):
        test = W[i]*(z[i]*F[i-1] - b[i]*W[i-1]) - a[i]*F[i]*F[i-1]
        zero(f"recursion {i}", test + b[i]*b[i-1]*R)
        root = -a[i]*z[i-1]/(b[i]*b[i-1])
        reduced = R.subs(c, root).subs(q[i], r-b[i]*a[i-1]/z[i-1])
        zero(f"cancellation {i}", reduced)
    zero("product", s.rem(s.prod(W) - c*s.prod(F), R, c, domain="EX"))
    print("PASS S5-6  pencil, three recursions, pole cancellations and product")


def check_exception():
    h, L, p, r = s.symbols("h L p r")
    k = (h+L)/(h+1)
    theta = s.diag(1, 1, L)
    T = -s.eye(3) + theta*S/h + h*S.T*theta.inv()
    g = -p*h*(h+1)/(h**3+L)
    gamma = g*s.Matrix([1, k, L])
    zero("exception coefficient determinant", T.det() - 2 - L/h**3 - h**3/L)
    for entry in T*gamma + p*e:
        zero("gamma", entry)
    u, d = s.diag(k, L, L)*S, s.diag(1, 1, k)*S.T
    for entry in u*e*g - theta*S*gamma:
        zero("forward", entry)
    for entry in d*e*g - S.T*theta.inv()*gamma:
        zero("backward", entry)
    q = -s.diag(*list((u/h + h*d)*e))
    W = s.Matrix([[1, -1, 1], [1, 2, 0], [1, -1, -1]])
    u, d, q = [(W.inv()*M*W).applyfunc(s.factor) for M in (u, d, q)]
    for M, sign in [(u+q, -1), (d+q, 1)]:
        zero("hidden row 1", M[0, 1] - sign*(L-1)/3)
        zero("hidden row 2", M[0, 2] - (L-1)/3)
    variables = s.symbols("x y z w A B C E")
    x, y, z, w, A, B, C, E = variables
    du = s.Matrix([[0, 0, 0], [0, x, y], [0, x, y]])
    dd = s.Matrix([[0, 0, 0], [0, z, w], [0, -z, -w]])
    dq = s.Matrix([[0, 0, 0], [0, A, B], [0, C, E]])

    def coefficients(U, D, dU, dD):
        N = U + q
        dN = dU + dq
        d2 = dN*U + N*dU
        d3 = dN*N*U + N*d2 + dD*U**2 + D*(dU*U+U*dU)
        return d2, d3

    a2, a3 = coefficients(u, d, du, dd)
    b2, b3 = coefficients(d, u, dd, du)
    equations = [a2[1, 0], b2[1, 0]]
    for M in (a3, b3):
        equations.extend([M[0, 1], M[0, 2], M[1, 0]])
    matrix, rhs = s.linear_eq_to_matrix([s.factor(z) for z in equations], variables)
    if rhs != s.zeros(8, 1):
        raise ArithmeticError("unexpected affine term")
    det = s.factor(matrix.det(method="domain-ge"))
    expected = (h**2*L**2*(h+2)*(2*h+1)*(L-1)**8*(3*h+2*L+1)
                *(5*h**2+9*h+5)*(h*L+2*h+3*L)/(6561*(h+1)**10))
    zero("eight-variable determinant", det-expected)
    print("PASS S6-9  exceptional rate lists, row reduction and 8 by 8 determinant")
    print(f"det = {det}")

def check_local_identities():
    x, w, B0, B1 = s.symbols("x w B0 B1")
    root_poly = w**2+w+1
    F = [a/(1-a) for a in (x, w*x, w**2*x)]
    diag = x**3/(1-x**3)
    adj = s.together(sum(F) - 3*diag).as_numer_denom()[0]
    zero("fold average", s.rem(adj, root_poly, w))
    tests = [B0 + 2*B1, (F[0] - diag)*B0 + (2*diag-2*F[0])*B1]
    det = s.linear_eq_to_matrix(tests, (B0, B1))[0].det()
    zero("fold constraints", det + 4*(F[0]-diag))
    C, kappa = s.symbols("C kappa")
    D = kappa+(kappa+1)*C
    T = s.Matrix([[C, D], [1, 0]])
    zero("closed gap", (T**3)[1, 0]-(C+1)*(C+kappa))
    H, a, b, c, d, m = s.symbols("H a b c d m")
    val = 3*(H+c-a-b) - 4*(H-d)
    zero("extreme comparison", val.subs(b, H+c+d-a-m) - (3*m+d-4*H))
    print("PASS S11-12  singular fold constraints, projective cube, equal-trace step")


def check_hidden():
    a, b, li, lj, x = s.symbols("a b lambda_i lambda_j x")
    h, C, D = s.symbols("h C D")
    zero("column source", C - (C/h+h*D)*x + D*x**2 - (1-x/h)*(C-h*x*D))
    zero("row source", C - (C/(h*li)+h*li*D)*li*x + D*li**2*x**2
         - (1-x/h)*(C-h*x*li**2*D))
    A, E, F = s.symbols("A E F")
    L = a-b*lj/li*x**2
    dB = x*(A+lj*x*E+lj**2*x**2*F)/L
    dM = -(E+A+F) + (1-x)*(F*(1-lj*x) - b/li*dB)
    W = (-a*(E+A) - (a*(1+lj)*F+b*A/li)*x
         + (b*(1+lj)*A/li+a*lj*F)*x**2 + b*lj/li*(E+F)*x**3)
    zero("hidden cubic", L*dM-W)
    rho, w = s.symbols("rho omega")
    for i, j in [(1, 2), (2, 1)]:
        R1 = (1-w**i*x)*(rho-x**2)*(rho-w**j*x**2)
        R2 = (1-w**j*x)*(rho-w**i*x**2)**2
        res = s.resultant(R1, R2, x)
        mod = s.factor(s.rem(res, w**2+w+1, w))
        if mod == 0:
            raise ArithmeticError("resultant vanished")
        print(f"row {i} resultant = {mod}")
        norm = s.factor(s.resultant(mod, w**2+w+1, w))
        print(f"row {i} field norm = {norm}")
        for factor, mult in s.factor_list(norm, rho)[1]:
            if s.factor(factor) not in (rho, rho-1, rho**2+rho+1):
                raise ArithmeticError(f"unexpected rho factor {factor} multiplicity {mult}")
    print("PASS S14-15  leading sources, hidden cubic and both resultants")


def check_mixed():
    # A positive nonconstant ring with P0 proportional to the identity.
    v, tau, h = s.Integer(4), s.Rational(7, 5), s.Rational(9, 10)
    u = s.diag(4, 8, 16)*S
    d = u.T/v
    q = -s.diag(*list((u+d)*e))
    L = -q-d*S
    if L*S != u:
        raise ArithmeticError("physical equation")
    W = L.inv()
    S0 = sum((S**n*W*(S.T)**n/v**n for n in range(3)), s.zeros(3))/(1-v**-3)
    if S0 != W+S*S0*S.T/v:
        raise ArithmeticError("congruence series")
    K = S0*(v*S)*S0.inv()
    if u+q*K+d*K**2 != s.zeros(3):
        raise ArithmeticError("returned equation")
    H = tau*K*(s.eye(3)-h*K).inv()
    if H*S0 != S0*tau*v*(S.T-h*v*s.eye(3)).inv():
        raise ArithmeticError("returned retained letter")
    print("PASS S17  zero-frequency congruence on a rational nonconstant ring")


def main():
    print("Python", sys.version.split()[0], "SymPy", s.__version__)
    check_curve()
    check_exception()
    check_local_identities()
    check_hidden()
    check_mixed()
    print("All finite exact checks passed. Analytic and statistical arguments require review.")


if __name__ == "__main__":
    main()
