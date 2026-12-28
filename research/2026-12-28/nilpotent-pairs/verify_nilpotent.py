"""Exact checks of the algebra in Nilpotent-Pairs.tex with SymPy."""
import sys
import sympy as s


def check(label, value):
    remainder = s.factor(value)
    if remainder != 0:
        raise ArithmeticError(f"{label} failed with discrepancy {remainder}")


h, a, b, d, g, f, t, w, u, v, c, rho = s.symbols("h a b d g f t w u v1 c rho")
A, B = a*b*f, d*g*t
P = u*v*w-u*f*t-a*d*w-b*g*v
F, G = u*w-g*b, v*w-f*t
p, k, l = (a*w+g*t*c)/F, (f*b+d*w*c)/G, (b*v+d*t*c)/G
U, V = u+a, v+d
X, Y = U*w+g*(t-b), V*w+f*(b-t)
Dp = U*V*w-U*f*t-V*g*b
Dk = X*Y-w*(a*Y+d*X)
ell, Z = rho*g*t/a, rho*d/a
R = Y-Z*X


def on_curve(expr):
    num = s.together(expr).as_numer_denom()[0]
    return s.rem(num, B*c**2-P*c+A, c)


def balance(expr):
    return s.factor(expr.subs(f, rho**2*d*g*t/(a*b)))


def kernel():
    z = s.symbols("z")
    U0 = s.Matrix([[0, a, 0], [0, 0, 0], [b, 0, 0]])
    D0 = s.Matrix([[0, 0, g], [d, 0, 0], [0, 0, 0]])
    Qs = s.Matrix([[-u, 0, 0], [0, -v, f], [0, t, -w]])
    K = s.Matrix([[0, p, 0], [k, 0, 0], [l, 0, 0]])
    check("pencil", (-Qs-U0/z-D0*z).det()-(P-A/z**2-B*z**2))
    check("product", on_curve(p*k-c))
    for entry in U0+Qs*K+D0*K**2:
        check("kernel equation", on_curve(entry))
    check("bottom product", on_curve(F*p*l-a*b-u*t*c))
    print("PASS S3 determinant, two-sheet kernel equation and products")


def active_variation():
    x, y, alpha, eta, A0 = s.symbols("p k lambda eta A")
    M = s.Matrix([[1, -(1+x)/(1+y)], [-(1+y)/(1+x), 1]])
    for entry in s.Matrix([[1+y, 1+x]])*M:
        check("active row", entry)
    for entry in M*s.Matrix([1+x, 1+y]):
        check("active column", entry)
    q = 1-(1-x*y)/2*(1/(1+x)+1/(1+y))
    K = s.Matrix([[0, x], [y, 0]])
    rel = s.diff((K+eta*alpha*M).det(), eta).subs(eta, 0)/K.det()/2
    check("relative product", rel+alpha*q/(x*y))
    check("odd trace", (1/x+x/rho)/(2*(A0/x**3-A0*x/rho**2))
          - x**2/(2*A0*(1-x**2/rho)))
    print("PASS S6-7 active row, column, relative determinant and odd trace")


def sheet_identity():
    M, N, E, x, y = s.symbols("M N E x y")
    left = (M*(1-x)/(N+E*x) - x/rho*M*(1-y)/(N+E*y))/(1-x/rho)
    right = M*((1+rho)*N+E*(x+y+rho-rho**2))/(N**2+N*E*(x+y)+E**2*rho**2)
    check("sheet combination", (left-right).subs(y, rho**2/x))
    for label, m, n, k0, den, diff in [
        ("p", F, U*w-g*b, g*t, Dp/d, -a*R/d),
        ("k", G, v*w+f*(b-t), d*w, Dk/(g*t), rho*R)
    ]:
        calD = (n**2+n*k0*P/B+k0**2*rho**2)/m
        calN = (1+rho)*n+k0*(P/B+rho-rho**2)
        check(f"{label} denominator", balance(calD-den))
        check(f"{label} numerator", balance(calN-den-diff))
    check("cubic", w*Dp-(X*Y-b*f*X-g*t*Y))
    top = g*b/U+f*t/V
    check("extreme root", Dp.subs(w, top))
    check("X at extreme", X.subs(w, top)-t*(g+f*U/V))
    check("Y at extreme", Y.subs(w, top)-b*(f+g*V/U))
    y0 = f*U/(g*V)
    l0 = (b+t*y0)/top
    check("p=-1 at extreme", u-g*l0+a)
    check("k at extreme", V*y0-f*l0)
    check("special determinant", V*top-f*t-V*g*b/U)
    check("exception ratio", balance(b*f/(t*rho*g)-Z))
    print("PASS S8 both sheet combinations, factors and largest spectral point")

def diagonal_equations():
    z, q01, q02, q10, q20, d00, d11, d12, d22 = unknowns = s.symbols(
        "z0 q01 q02 q10 q20 d00 d11 d12 d22")
    rhs00 = z+q01*k+q02*l+d00*c
    rhs11 = z+q10*p+d11*c+d12*p*l
    rhs21 = q20*p+d22*p*l
    J0 = a*d*w**2-g*b*f*t
    W = P-2*B*c
    check("coefficient 1", G*(F-2*g*t*k)-(w*W+J0))
    check("coefficient 2", F*(G-2*d*w*p)-(w*W-J0))
    check("J0", balance(J0-a*d*(w**2-ell**2)))
    check("sheet factor", balance(on_curve(W*(rho-c)-(P-2*B*rho)*(rho+c))))
    trace_test = c*(P-2*B*rho)-rho*B*(1-c/rho)*(rho-c)
    check("lambda form", balance(on_curve(trace_test)))
    N1 = w*((z+d00*c)*G+q01*(f*b+d*w*c)+q02*(b*v+d*t*c))
    N1 += g*c*(q20*G+d22*(b*v+d*t*c))
    N2 = w*((z+d11*c)*F+q10*(a*w+g*t*c)+d12*(a*b+u*t*c))
    N2 += f*(q20*(a*w+g*t*c)+d22*(a*b+u*t*c))
    check("first row", on_curve(N1-G*(w*rhs00+g*k*rhs21)))
    check("second row", on_curve(N2-F*(w*rhs11+f*rhs21)))
    N1 = s.expand(N1).subs(c**2, (P*c-A)/B).expand()
    N2 = s.expand(N2)
    n10, n11 = N1.subs(c, 0), N1.coeff(c)
    n20, n21 = N2.subs(c, 0), N2.coeff(c)
    L = s.cancel((n10+n20)/w)
    m0, n0 = s.symbols("m0 n0")
    phase = {u: w+m0-a, v: w+n0-d}
    general = [n10, n11, n20, n21]
    coefficient_ids = [(0, 3), (0, 0), (0, 2), (0, 1), (1, 0), (1, 3),
                       (2, 2), (2, 1), (3, 3)]
    rows = [s.Poly(general[i].subs(phase), w).nth(power) for i, power in coefficient_ids]
    M = s.linear_eq_to_matrix(rows, unknowns)[0]
    determinant = s.factor(M.det(method="domain-ge"))
    if determinant != -a**3*b**4*f**3*g*t:
        raise ArithmeticError("general elimination determinant")
    print("S10 general coefficient determinant =", determinant)
    equations = [n10-rho*n21, n20-rho*n11, (P-2*B*rho)*(n10-n20)-J0*L]
    exceptional = {b: t, a: rho*d, f: rho*g, n0: m0}
    sets = [(3, 2, 1, 0), (3, 2, 1), (5, 4)]
    rows = []
    for eq, powers in zip(equations, sets):
        poly = s.Poly(eq.subs(phase).subs(exceptional), w)
        if poly.degree() > max(powers):
            raise ArithmeticError("unexpected polynomial degree")
        rows += [poly.nth(power) for power in powers]
    matrix = s.linear_eq_to_matrix(rows, unknowns)[0]
    det = s.factor(matrix.det(method="domain-ge"))
    E = d*m0+g*t-(1+rho)*d**2
    expected = -rho**8*d*g**2*t**3*(rho-1)**2*E*(E**2-4*rho*d**4)
    check("coefficient determinant", det-expected)
    physical = {m0: (1+h)*(rho*d+h*d-t)/h, g: d*(1+h)/h}
    actual = s.factor(det.subs(physical))
    expected = -rho**8*d**9*t**3*(rho-h**2)**2*(rho-1)**2*(rho+h**2)*(1+h)**2/h**5
    check("physical determinant", actual-expected)
    print("S9 physical determinant =", actual)
    print("PASS S9-10 diagonal equations, exceptional system and general elimination")


def main():
    print("Python", sys.version.split()[0], "SymPy", s.__version__)
    kernel()
    active_variation()
    sheet_identity()
    diagonal_equations()
    print("All finite checks passed. Analytic claims require independent review.")


if __name__ == "__main__":
    main()
