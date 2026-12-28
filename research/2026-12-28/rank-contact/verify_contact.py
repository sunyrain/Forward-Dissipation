"""Algebra checks for Rank-Contact.tex. Requires Python 3 and SymPy."""
import sympy as S

checks = 0


def zero(expr):
    global checks
    numerator = S.together(expr).as_numer_denom()[0]
    if S.expand(numerator) != 0:
        raise ArithmeticError(S.factor(numerator))
    checks += 1


def check(flag):
    global checks
    if not flag:
        raise ArithmeticError("failed exact comparison")
    checks += 1


def frame():
    # Work from the entrance row, independently solving the column identities.
    C, L, x, mu, u, v, s, z = S.symbols("C L x mu u v s z")
    d = mu * x / (1 + mu**2 / v)
    q = (1 + mu**2 / v) * ((1 + mu / v) * C + L) / (x * (1 - mu))
    a = u * (1 + 1 / v) + q * (1 - mu) * (L + (1 + mu) * C / v)
    U = S.Matrix([[u, -mu * L - mu**2 * C / v], [C, d]])
    Q = S.Matrix([[-a, L], [L, -x]])
    D = U.T / v
    G = U + Q + D
    e = S.Matrix([1, q])
    K = S.Matrix([[1, 0], [q * (1 - mu), mu]])
    for expr in list(G * e) + list(U + Q * K + D * K**2):
        zero(expr)
    t, m = U.trace(), -G.trace()
    lam = (u * x / (1 + mu**2 / v) + L * C + mu * C**2 / v) * (1 - mu) * (1 - mu / v)
    zero(U.det() * (1 - mu) * (1 - mu / v) - lam * mu)
    X = 1 / z + z / v - 1 - 1 / v
    fold = U.det() * X**2 - (t * s + lam) * X + s * (s + m)
    pencil = U / z + Q + D * z - s * S.eye(2)
    zero(pencil[0, 0] * pencil[1, 1] - pencil[0, 1] * pencil[1, 0] - fold)
    zero(lam.subs(mu, 0) - u * x - L * C)
    zero(m.subs(mu, 0) - x - (C / v + L) * (C + L) / x)
    # Analytic coefficients of the small-root right vector, including t=0.
    dy = (u * x + L * C) / (u * (s + x) + L * C)
    db = L * s / (u * (s + x) + L * C)
    zero(u * db + (dy - 1) * L)
    zero(C * db + x - (s + x) * dy)


def signs():
    p, l, x, b, rho, t = S.symbols("p l x b rho t")
    k = 1 + p**2
    # m and lambda when LC is negative, after setting t=1.
    m = x - rho * (k - b - p**2 / b) / x
    lam = x - rho
    zero(x * (b - rho + 2 * x - k - m) - lam * (b + x - k) + rho * p**2 / b)
    zero(m - lam - rho * (b + x - k + p**2 / b) / x)
    C, L = S.symbols("C L")
    m0 = x + (C * p**2 + L) * (C + L) / x
    for sign in (-1, 1):
        zero(m0 - x - (1 + sign * p)**2 * C * L / x - (L - sign * p * C)**2 / x)


def products():
    s, t, lam, m, q, v, h, z = S.symbols("s t lam m q v h z")
    C, L, x, w, b, y, P0, W0 = S.symbols("C L x w b y P0 W0")
    a = 1 + 1 / v - 2 / (h * v)
    B = 1 + 1 / (h * v)
    H = (1 - 1 / v) * (1 - 1 / (h * v))
    zero(a * B - H - 2 * (1 - 1 / (h**2 * v)) / v)
    weight = (1 - b * q) / (1 - b * w)
    scalar = weight * z / (1 - h * z) + (1 - weight) * y / (1 - h * y)
    Z = scalar / (1 + h * scalar)
    zero(Z.diff(b).subs(b, 0) - (w - q) * (z - y) * (1 - h * z) / (1 - h * y))
    zero((C / z + L) / (s + x) - (C + L) / x
         - (C * (1 / z - 1) - s * (C + L) / x) / (s + x))
    X = s * (s + m) / (t * s + lam)
    root_sum = v * X + v + 1
    fsum = P0 * (root_sum / v - 2 - 2 * h + h * root_sum) + s * W0 * (h * root_sum - 2)
    NW = s**2 * (s + m) + a * s * (t * s + lam)
    NP = B * s * (s + m) + H * (t * s + lam)
    zero(s * fsum / (v * X * (t * s + lam))
         - h * (W0 * NW + P0 * NP) / ((s + m) * (t * s + lam)))
    num = (W0 * NW + P0 * NP).subs({
        W0: L * (C + L) / x, P0: L * C, s: -x,
        m: x + (C / v + L) * (C + L) / x, lam: t * x + L * C,
    })
    zero(num - L * (C + h * v * L) * (v * L**2 - C**2) / (h * v**2))

def obstruction():
    s, t, m, lam, a, B, H, x, y, ap = S.symbols("s t m lam a B H x y ap")
    NW = s**2 * (s + m) + a * s * (t * s + lam)
    NP = B * s * (s + m) + H * (t * s + lam)
    denom = (s + m) * (t * s + lam)
    polynomials = [NW, s * NW, NP, s * NP, denom * (s + x) * (s + y)]
    coeff = S.Matrix([[f.expand().coeff(s, j) for f in polynomials] for j in range(5)])
    R = a * H * lam * t + B * m * x * y - H * lam * (x + y)
    zero(coeff.det(method="domain-ge") - lam * (a * B - H) * (lam - m * t) * R)
    zero(x + a * (lam - t * x) / x - a * lam * (x + y - a * t) / (x * y)
         - (x - a * t) * (1 - a * lam / (x * y)))
    zero(a * H * lam * t + B * m * ap * lam - H * lam * (m + ap * t)
         - lam * ((B * ap - H) * m - H * (ap - a) * t))
    U = t * NW + (lam + t * x - a * t**2) * NP / B - denom * (s + x)
    zero(U.expand().coeff(s, 3))
    zero(U.expand().coeff(s, 2))
    zero(U.subs(t, 0).expand().coeff(s, 1) + lam * x)


def affine():
    v, h, c, k, z, s, t, w = S.symbols("v h c k z s t w")
    a = 1 + 1 / v - 2 / (h * v)
    B = 1 + 1 / (h * v)
    H = (1 - 1 / v) * (1 - 1 / (h * v))
    l = c / (v * (c - 1))
    x = c + l
    G = s**2 + (a + B * c) * s + H * c
    zero(G.subs(s, -x) + c * (c + h - 1) * (v * (c - 1)**2 - 1)
         / (h * v**2 * (c - 1)**2))
    zero(x.diff(c) - 1 + 1 / (v * (c - 1)**2))
    zero((l + c / v) - c * l)
    # Witness of J, with q1=1/9 and q2=1/3.
    G1 = G.subs({c: 2, v: 9, h: 1})
    G2 = G.subs({c: S.Rational(4, 3), v: 9, h: 1})
    omega1 = (14 + 2 * S.sqrt(17)) / 9
    zero(G1.subs(s, -omega1))
    zero(G2.subs(s, -S.Rational(16, 9)))
    check((omega1 - S.Rational(20, 9)).is_positive)
    # Verify that the two normalized products actually admit a constant.
    omega2 = S.Rational(20, 9)
    T1 = G1 / ((s + omega2) * (s + omega1))
    T2 = G2 / ((s + S.Rational(16, 9)) * (s + omega2))
    w1 = (143 + 33 * S.sqrt(17)) / 8
    zero(w1 * T1 + (1 - w1) * T2 - 1)


def triangular():
    z, s, c, l, v, h, kappa, d, b, b0, w, y = S.symbols("z s c l v h kappa d b b0 w y")
    k = 1 + 1 / v
    X = 1 / z + z / v - k
    x = c + l
    H = kappa * l
    M = kappa * (l + c / v)
    omega = x + H * c
    F = (X - s - M) * (d * X - s - x) - kappa * (l + c * z / v) * (c / z + l)
    zero(F - ((M - H * c) * s + d * X * (X - s - M) - (s + omega) * (X - s)))
    W = (1 - b0 * w) * (1 - b) / ((1 - b0) * (1 - b * w))
    zet = (w - 1) * (b - b0) / ((1 - b0) * (1 - b * w))
    zero(W - 1 - zet)
    scalar = W * z / (1 - h * z) + (1 - W) * y / (1 - h * y)
    zero(scalar / (1 + h * scalar) - z - zet * (z - y) * (1 - h * z)
         / (1 - h * y + h * zet * (z - y)))

def laurent():
    # Verify the singular coefficients directly from the triangular pencil.
    s, z, a, v, h, H, c, k, q = S.symbols("s z a v h H c k q")
    chi, beta = S.symbols("chi beta")
    xp = 1 / v - 1 / z**2
    zd2 = a * (s - H * c) - a**2 / (z**3 * xp)
    zd = z + a * q + zd2 * q**2
    X = 1 / zd + zd / v - k
    zero(X.diff(q).subs(q, 0) - a * xp)
    zero(X.diff(q, 2).subs(q, 0) / 2 - a * xp * (s - H * c))
    y = q - (H * c + k) * q**2
    poly = q * (1 - k * y + y**2 / v) - (1 + H * c * q) * y
    zero(poly.diff(q).subs(q, 0))
    zero(poly.diff(q, 2).subs(q, 0))
    b = -H * q - H * (s + c - 1) * q**2
    poly = b * (1 - s * q) + H * (1 + (c - 1) * y) * q
    zero(poly.diff(q, 2).subs(q, 0))
    # w0 = 1 - beta/H
    wd = 1 - beta / H + a * q / (H * z**2)
    zeta = (wd - 1) * b / (1 - b * wd)
    bz = beta * (s + c - 1 + beta - H) - a / z**2
    zero(zeta.diff(q).subs(q, 0) - beta)
    zero(zeta.diff(q, 2).subs(q, 0) / 2 - bz)
    zet = beta * q + bz * q**2
    Z = zd + zet * (zd - y) * (1 - h * zd) / (1 - h * y + h * zet * (zd - y))
    g = 1 - h * z
    zero(Z.diff(q).subs(q, 0) - a - beta * z * g)
    actual = Z.diff(q, 2).subs(q, 0) / S.Integer(2)
    second = zd2 + g * (bz * z + beta * (a - 1)) - h * beta * z * a - h * beta * z * g * (beta * z - 1)
    zero(actual - second)
    a0 = -beta * z * g
    quotient = -(c - 1) * (H + 1) + beta * (v - h * z**3) / (z**2 - v)
    zero(second.subs(a, a0) - a0 * quotient)
    f = (v - h * z**3) / (z * g)
    zero(quotient.subs(beta, -chi * (z**2 - v) / (2 * z * g))
         + (c - 1) * (H + 1) + chi * f / 2)
    zero(f - f.subs(z, v / z) - (z - v / z) * (h**2 * v - 1) / (g * (1 - h * v / z)))
    # First-order compatibility at the two preimages.
    r = S.symbols("r")
    D = r / c - 1
    G = r**2 - (1 + 1 / v - 2 / (h * v) + (1 + 1 / (h * v)) * c) * r
    G += (1 - 1 / v) * (1 - 1 / (h * v)) * c
    zero(2 * (h - D) + (h * D - 1 / v) * (v + 1 - v * r) + h * v * G / c)

def match():
    z, v, h, s, H = S.symbols("z v h s H")
    zs = v / z
    X = 1 / z + z / v - 1 - 1 / v
    R = (z - zs) * (z - 1 - H) / v + (1 - z) * (v - 1) / v
    Rs = (zs - z) * (zs - 1 - v * X + H) / v + (1 - zs) * (v - 1) / v
    zero(R - Rs)
    a, b, omega, mu, t, nu = S.symbols("a b omega mu t nu")
    # Check dX by differentiating the folded equation at t=1, m=lambda.
    displacement = -s * t + s * nu / (s + omega) + omega * s**2 * mu / (s + omega)
    trial = s + a * displacement
    det = (1 + a * t) * omega * a * mu / ((1 - a * mu) * (1 - a * mu / v))
    fold = det * trial**2 - (1 + a * t) * (s + omega) * trial + s * (s + omega + a * nu)
    zero(fold.diff(a).subs(a, 0))
    # Two families with v=9, one at zero retention and one inside the allowed h range.
    for hh in [S.Rational(1), S.Rational(9999, 10000)]:
        a = 1 + S.Rational(1, 9) - 2 / (9 * hh)
        b = 1 + 1 / (9 * hh)
        g = S.Rational(8, 9) * (1 - 1 / (9 * hh))
        c1, c2 = S.Integer(2), S.Rational(4, 3)
        x1, x2 = S.Rational(20, 9), S.Rational(16, 9)
        omega1 = ((a + b * c1) + S.sqrt((a + b * c1)**2 - 4 * g * c1)) / 2
        gam1, gam2 = g * c1 / omega1, g * c2 / x2
        check((omega1 - x1).is_positive)
        weight = S.cancel((x1 - gam2) / (gam1 - gam2), extension=True)
        root = (1 - z) * (9 - z) / (9 * z)
        def correction(c, x, omega):
            return root * (1 - hh * z) * (c * (1 / z - 1) - root) / (hh * (root + omega) * (root + x))
        hidden = weight * correction(c1, x1, omega1) + (1 - weight) * correction(c2, x2, x1)
        zero(hidden + hidden.subs(z, 9 / z) - 9 * root)
        response = (z - 9 / z) * (z - 1 - hidden) / 9 + (1 - z) * S.Rational(8, 9)
        # A rational numerator of degree <=2 in s after clearing the three basis terms.
        poly = S.cancel(response * (root + omega1) * (root + x1) / root, extension=True)
        points = [S.Rational(1, j) for j in (2, 3, 4)]
        interpolation = S.interpolate([(root.subs(z, u), S.cancel(poly.subs(z, u), extension=True))
                                       for u in points], s)
        zero(poly - interpolation.subs(s, root))

if __name__ == "__main__":
    for part in (frame, signs, products, obstruction, affine, triangular, laurent, match):
        old = checks
        part()
        print(f"{part.__name__:18s} {checks - old:3d} checks    PASS")
    print("Total exact checks:", checks)
    print("The analytic and statistical estimates require separate review.")
