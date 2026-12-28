"""Exact algebra checks for Period-Change.tex. Run with Python 3 and SymPy."""
from itertools import product
import sympy as S

VERSION = "1.0"
checks = 0


def zero(expr):
    global checks
    result = S.cancel(expr)
    if result != 0:
        raise ArithmeticError(result)
    checks += 1


def check(value):
    global checks
    if not value:
        raise ArithmeticError("failed exact test")
    checks += 1


def check_rows():
    # Differentiate the matrix polynomial, with all its coordinates independent.
    p, h, v, e = S.symbols("p h v e")
    u1, u2, w1, w2, x1, x2, s1, s2 = S.symbols("u1 u2 w1 w2 x1 x2 s1 s2")
    d1, d2, t1, t2, q1, q2, k1, k2, r1, r2 = S.symbols(
        "d1 d2 t1 t2 q1 q2 k1 k2 r1 r2"
    )
    a1, a2, b1, b2 = S.symbols("a1 a2 b1 b2")
    K = S.Matrix([[0, x1], [x2, 0]]) + e * S.Matrix([[a1, b1], [b2, a2]])
    U = S.Matrix([[0, u1], [u2, 0]]) + e * S.Matrix([[d1, q1], [q2, d2]])
    D = S.Matrix([[0, w1], [w2, 0]]) + e * S.Matrix([[d1 / v, t1], [t2, d2 / v]])
    Qs = -S.diag(s1, s2) + e * S.Matrix([[-r1, k1], [k2, -r2]])
    R = (U + Qs * K + D * K**2).diff(e).subs(e, 0)
    p0, L, dp = x1 * x2, a1 + a2, x1 * b2 + x2 * b1
    zero(R[0, 0] - (d1 * (1 + p0 / v) + k1 * x2 + w1 * x2 * L - s1 * a1))
    zero(R[1, 1] - (d2 * (1 + p0 / v) + k2 * x1 + w2 * x1 * L - s2 * a2))
    zero(R[0, 1] - (q1 + t1 * p0 - r1 * x1 + w1 * dp - s1 * b1))
    zero(R[1, 0] - (q2 + t2 * p0 - r2 * x2 + w2 * dp - s2 * b2))

    # Eliminate the two s_i with s_i*x_i = u_i + w_i*p.
    eq = {s1: (u1 + w1 * p0) / x1, s2: (u2 + w2 * p0) / x2}
    lam = u1 * u2 / p0 - w1 * w2 * p0
    tr_num = (1 + p0 / v) * (d1 * s2 + d2 * s1) + k1 * s2 * x2 + k2 * s1 * x1
    dp_num = (q1 + t1 * p0) * s2 * x2 + (q2 + t2 * p0) * s1 * x1
    dp_num -= p0 * (s2 * r1 + s1 * r2)
    zero((s2 * R[0, 0] + s1 * R[1, 1] - tr_num + lam * L).subs(eq))
    zero((s2 * x2 * R[0, 1] + s1 * x1 * R[1, 0] - dp_num + lam * dp).subs(eq))
    zero((u2 - v * w2 + v * w2 / u1 * (u1 - v * w1)).subs(
        u2, v**2 * w1 * w2 / u1
    ))

    # The scalar identity before substituting the equations of motion.
    scalar = sum(K * (S.eye(2) - h * K).inv()) / 2
    ell = (x1 + x2) / 2
    derivative = (1 - h**2 * p0) * (b1 + b2) / 2 + h * (1 + h * ell) * dp
    derivative += ((1 + h**2 * p0) / 2 + h * ell) * L
    zero(scalar.diff(e).subs(e, 0) * (1 - h**2 * p0)**2 - derivative)
    cp = h * (1 + h * ell) + (1 - h**2 * p) * (w1 / s1 + w2 / s2) / 2
    zero(cp.subs({x1: (u1 + w1 * p) / s1, x2: (u2 + w2 * p) / s2})
         - h - ((w1 + h**2 * u1) / s1 + (w2 + h**2 * u2) / s2) / 2)

    # Proportional case at s_1=0, zeta=p+v. Verify the leading half-factor.
    zeta = S.symbols("zeta")
    lam = w1 * w2 * (v**2 / p - p)
    xi = p * s2 / (w2 * zeta)
    leading = -w1 * p * s2 / (lam * xi)
    zero(S.cancel(leading.subs(p, zeta - v)).subs(zeta, 0) - S.Rational(1, 2))

def check_moments():
    h, v, e, X, Y, a, b, B, C = S.symbols("h v e X Y a b B C")
    d1 = C * (X + a - Y - b)
    d2 = C * (X - a - Y + b)
    U = S.Matrix([[0, X + a], [X - a, 0]])
    U += e * S.Matrix([[d1, -d1 + B], [-d2 - B, d2]])
    D = S.Matrix([[0, Y + b], [Y - b, 0]])
    D += e * S.Matrix([[d1 / v, -d1 / v - B], [-d2 / v + B, d2 / v]])
    Q = -S.diag(X + Y + a + b, X + Y - a - b)
    up2 = sum(Q * U + h * U**2) / 2
    down2 = sum(Q * D + D**2 / h) / 2
    up3 = sum(Q**2 * U + D * U**2 + h * (U * Q * U + Q * U**2) + h**2 * U**3) / 2
    zero(up2.subs(e, 0) + 2 * X**2 + X * Y + a * b - (1 + h) * (X**2 - a**2))
    zero(up2.diff(e).subs(e, 0) + (a + b + 2 * h * a) * B - 2 * h * a * (a - b) * C)
    zero(down2.diff(e).subs(e, 0) - (a + b + 2 * b / h) * B - 2 * b * (a - b) * C / (h * v))
    zero(up3.diff(e).subs({e: 0, b: a, B: 0}) + 2 * C * (X - Y) * a**2 * (1 + h)**2)


def check_equal():
    v, h, c, y, d, F, t, m, z, b, x, l, s = S.symbols("V h c y d F t m z b x l s")
    ez = (1 - z) * (v - z) / z
    poly = d + (F - s) * t + (d / v) * t**2
    base = {t: -z, d: -v, F: -v - 1, b: -c, x: -y, l: -c - y, s: ez}
    td = z * (v + z**2) / (v * (v - z**2))
    tf = -z**2 / (v - z**2)
    zero(poly.subs(base))
    zero((poly.diff(d) + td * poly.diff(t)).subs(base))
    zero((poly.diff(F) + tf * poly.diff(t)).subs(base))
    md = td.subs(z, 1)
    mf = tf.subs(z, 1)
    bd = (c - y) / (v - 1)
    lf = (c + v * y) / (2 * v)
    bf = S.cancel((lf + (c - y) * mf) * v / (v + 1))
    zero((1 + 1 / v) * bd + (y - c) * md)
    zero((1 + 1 / v) * bf - lf + (y - c) * mf)

    # Check K's first off-diagonal and second top-left equations directly.
    beta = z * (b + l * t + x * t**2) / (v - z * t)
    gamma = t * v * (1 - z) * (c - y * z) / (d * (v - z * t))
    Y = z * gamma * (l + x * (z + t) + beta) / (v - z**2) + h * beta * gamma / (1 - h * t)
    e = S.symbols("e")
    ue = S.Matrix([[v, e * b], [e * c, d]])
    de = S.Matrix([[1, e * x], [e * y, d / v]])
    qe = S.Matrix([[-v - 1 - ez, e * l], [-e * (c + y), -d / t - d * t / v]])
    ke = S.Matrix([[z + e**2 * (Y - h * beta * gamma / (1 - h * t)), e * beta], [e * gamma, t]])
    res = ue + qe * ke + de * ke**2
    zero(res[0, 1].diff(e).subs(e, 0))
    zero(res[1, 0].diff(e).subs(e, 0))
    zero(res[0, 0].diff(e, 2).subs(e, 0))

    G = z * (1 - z) * (c - y * z) / (v + z**2)
    Y0 = -z * G * (c + y) / (v - z**2) - (z + h * v) * G**2 / ((v - z**2) * (1 + h * z))
    zero(Y.subs(base) - Y0)
    Yd = S.factor((Y.diff(d) + td * Y.diff(t) + bd * (Y.diff(b) + Y.diff(x) / v)).subs(base))
    Yf = S.factor((Y.diff(F) + tf * Y.diff(t) + bf * (Y.diff(b) + Y.diff(x) / v) + lf * Y.diff(l)).subs(base))

    # Check the complex and real pole orders in rational coordinates.
    pole = v + z**2
    # Here reduction mod v+z^2 uses v=-z^2. Work over Q(h,c,y,z).
    def lead(fun, order):
        return S.factor(S.cancel(fun * pole**order).subs(v, -z**2))

    zero(lead(Yf, 3) - (2 * z * tf * S.cancel(Y0 * pole**2)).subs(v, -z**2))
    zero(lead(Yd, 3))
    zero(lead(Y0, 3))
    zero(S.cancel(Yd * (1 + h * z)**2).subs(z, -1 / h)
         - (-h**2 * G**2 * td).subs(z, -1 / h))
    zero(Yd.subs(y, -h * c)
         - c**2 * z**2 * (h + 1) * (z - 1) * (h * v + z) / (v * (z**2 - v) * (v - 1) * pole))

    # For the mixed comparison verify both branch evaluations and the product.
    exceptional = S.factor(Y0.subs(y, -h * c))
    zero(exceptional - c**2 * z**2 * (v + z) * (z - 1) * (h**2 * z**2 - 1)
         / ((z**2 - v) * pole**2))
    phi = S.cancel(v / z * exceptional + z * exceptional.subs(z, v / z))
    zero(phi.subs(z, 0))
    zero(phi.subs(z, 1) - 2 * c**2 * (h**2 * v**2 - 1) / (v + 1)**2)

def finite_jacobian(values, h):
    # Compute six or more high-frequency rows directly by Taylor recurrence.
    # The seventh constraint fixes the entrance row. All entries are rational.
    u1, u2, w1, w2, v = map(S.Rational, values)
    check(u1 * u2 == v**2 * w1 * w2 and h**2 * v > 1)
    U = S.Matrix([[0, u1], [u2, 0]])
    D = S.Matrix([[0, w1], [w2, 0]])
    Q = -S.diag(u1 + w1, u2 + w2)
    one = S.ones(2, 1)
    Z = S.zeros(2)
    columns = []
    for j in range(7):
        d1, d2, q1, q2, t1, t2, k1 = list(S.eye(7).col(j))
        k2 = v * w2 * k1 / u1
        dU = S.Matrix([[d1, q1], [q2, d2]])
        dD = S.Matrix([[d1 / v, t1], [t2, d2 / v]])
        dO = S.Matrix([[0, k1], [k2, 0]])
        dQ = dO - S.diag(*((dU + dD + dO) * one))
        # Solve the four linearized equations of K_0 at the swap matrix.
        K0 = S.Matrix([[0, 1], [1, 0]])
        M = S.Matrix(2, 2, S.symbols("m0:4"))
        dK = dU + dQ * K0 + Q * M + dD + D * (K0 * M + M * K0)
        L, b = S.linear_eq_to_matrix(list(dK), list(M))
        M = L.inv() * b
        zero(M[0] + M[1])
        zero(M[2] + M[3])
        row = [M[0] + M[2]]
        ks, dks, hs, dhs = [Z, U], [Z, dU], [Z, U], [Z, dU]
        row.append(sum(dU) / 2)
        for n in range(2, 11):
            A = sum((ks[i] * ks[n - 1 - i] for i in range(1, n - 1)), Z)
            dA = sum((ks[i] * dks[n - 1 - i] + dks[i] * ks[n - 1 - i]
                      for i in range(1, n - 1)), Z)
            ks.append(Q * ks[n - 1] + D * A)
            dks.append(dQ * ks[n - 1] + Q * dks[n - 1] + dD * A + D * dA)
            hs.append(ks[n] + h * sum((ks[i] * hs[n - i] for i in range(1, n)), Z))
            dhs.append(dks[n] + h * sum((dks[i] * hs[n - i] + ks[i] * dhs[n - i]
                                         for i in range(1, n)), Z))
            row.append(sum(dhs[n]) / 2)
        columns.append(row)
    jac = S.Matrix(columns).T
    pivots = jac.T.rref()[1]
    check(len(pivots) == 7)
    check(jac.extract(pivots, range(7)).det() != 0)
    return pivots


if __name__ == "__main__":
    print("Period-Change exact checks", VERSION)
    check_rows()
    print("Riccati rows, trace, poles and scalar                  PASS")
    check_moments()
    print("Physical and downward coefficients                  PASS")
    check_equal()
    print("Equal-rate jets, imaginary/real poles and product   PASS")
    tests = {
        "proportional": (6, 3, 2, 1, 3),
        "equal holding": (3, "16/7", 1, "12/7", 2),
        "equal drift": (2, "9/7", 1, "2/7", 3),
        "generic": (6, 2, 1, 3, 2),
        "up constant": (4, 4, 1, 4, 2),
        "down constant": (8, 2, 1, 1, 4),
    }
    print("Exact independent rows (0 = entrance, k = s^(-k) coefficient)")
    for label, h in product(tests, (S.Rational(1), S.Rational(9, 10))):
        pivots = finite_jacobian(tests[label], h)
        print(f"  {label:16s} h={str(h):4s}   {pivots}")
    print("Total exact checks:", checks)
    print("All passed. These computations do not prove the uniform inverse.")
