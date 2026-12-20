"""Finite examples for Finite-Network-Queries.tex. Python 3.12, SymPy 1.14.

The tests use exact arithmetic, including all series coefficients. The
Sylvester examples test polynomial algebra; they need not be irreducible
physical networks. The passage tests start from rates.
"""
from itertools import product

import sympy as sp

from check_stationary import mixing_example, path_kernel, require, zero

Q = sp.Rational


def resultant_checks():
    for a, b in product(range(1, 49), repeat=2):
        centers = sorted([i+a for i in range(2*b)]+[i+b for i in range(2*a)])
        require(sum(abs(j-c) for j, c in enumerate(centers)) == 2*a*b, "Sylvester shifts")
    s, z, w = sp.symbols("s z w")
    for a, b, g in product(range(1, 4), range(1, 4), (1, 2)):
        f = (s+13)*sp.prod(z*(s+i)**g-i*z*z-1 for i in range(2, a+2))
        h = (s+17)*sp.prod(z*(s+i)**g-i*z*z-2 for i in range(7, b+7))
        result = sp.resultant(f, h, z)
        require(sp.degree(result, s) == 2*(a+b+g*a*b), "degree at the bound")
    # Same mean rate; the positive roots agree to order two but not three.
    f, h = (s+3)*z-2*z*z-1, (s+5)*z-3*z*z-2
    require(sp.factor(sp.resultant(f, h, z)) == s*s, "one-state degree")
    # Add a common nuisance factor, then keep the lowest w coefficient.
    f, h = f*(z+2), h*(z+2)
    result = sp.Poly(sp.resultant(f, h+w*z*z, z), w)
    order = min(j for j, in result.monoms())
    require(order == 1, "remove common factor")
    poly = sp.Poly(result.nth(order), s)
    require(min(j for j, in poly.monoms()) == 2, "retain the contact order")
    print("PASS  2304 center lists, 18 sharp degrees, common factor and order-two contact")


def raw_system(B, U, D, coeffs):
    """Equation (8), in increasing powers of z. Return matrix and right side."""
    n, u = B.rows, len(coeffs)-1
    A = sp.zeros(n*(u+1), n*u)
    rhs = sp.zeros(n*(u+1), 1)
    e = sp.ones(n, 1)
    for i in range(u+1):
        r = slice(n*i, n*(i+1))
        rhs[r, :] = coeffs[i]*U*e
        if i < u:
            A[r, n*i:n*(i+1)] = B
            A[r, :n] += coeffs[i+1]*D
        if i+1 < u:
            A[r, n*(i+1):n*(i+2)] = -D
        if i:
            A[r, n*(i-1):n*i] -= U
    return A, rhs


def scalar_recursions(K, U, D, B, landings, rho, p):
    n, u = K.rows, len(landings)
    coeffs = K.extract(landings, landings).charpoly().all_coeffs()
    require(all(not c for j, c in enumerate(coeffs) if j % p), "periodic powers")
    A, rhs = raw_system(B, U, D, coeffs)
    pivots = list(A.T.rref()[1])
    require(len(pivots) == n*u, "full column rank")
    sol = A.extract(pivots, range(n*u)).inv()*rhs.extract(pivots, [0])
    zero(A*sol-rhs, "all coefficient rows")
    values = []
    for j in range(2*u+3):
        val = sol[j*n:(j+1)*n, :] if j < u else sp.zeros(n, 1)
        for i in range(1, min(u, j)+1):
            val -= coeffs[i]*values[j-i]
        values.append(val)
        zero(val-K**(j+1)*sp.ones(n, 1), "extract the total")
    for z in (Q(1, 5), Q(4, 3), Q(11, 5)):
        P = lambda t: sum(c*t**i for i, c in enumerate(coeffs))
        require((B-z*U-D/z).det() == (B-D*K).det()*P(z)*P(rho/z), "spectral factors")
    return A.rows


def passage_checks():
    rows = 0
    for p in (1, 2, 3):
        K, _, U, D, B, rho = mixing_example(p)
        rows += scalar_recursions(K, U, D, B, list(range(2*p)), rho, p)
    for p, split in product((1, 2, 3), (False, True)):
        for x in (Q(1, 2), Q(1)):
            s = x+2/x-3
            word = ("S" if split else "P")*p
            rho = Q(2, 9) if split else Q(1, 4)
            K, edges, _ = path_kernel(word, split, x)
            n = K.rows
            U, D, Z = sp.zeros(n), sp.zeros(n), sp.zeros(n)
            for i, j, a, b, d in edges:
                if d:
                    U[i, j] += a
                    D[j, i] += b
                else:
                    Z[i, j] += a
                    Z[j, i] += b
            B = sp.diag(*[s+t for t in (U+D+Z)*sp.ones(n, 1)])-Z
            landings = sorted({j for i, j, a, b, d in edges if d})
            rows += scalar_recursions(K, U, D, B, landings, rho, p)
    print(f"PASS  15 matrix systems, {rows} rows, both singular and full-rank passage matrices")


def series_checks(p):
    """At zero, differentiate the raw matrix equation and the tilted eigenproblem."""
    K, H, U, D, B, _ = mixing_example(p)
    n = K.rows
    I, e = sp.eye(n), sp.ones(n, 1)
    pi = (K.T-I).nullspace()[0].T
    pi /= sum(pi)
    J = sp.kronecker_product(H, I)-sp.kronecker_product(D, K.T)
    coeff = [K]
    for j in range(1, 4):
        rhs = -coeff[j-1]+D*sum((coeff[k]*coeff[j-k] for k in range(1, j)), sp.zeros(n))
        coeff.append((J.inv()*rhs.reshape(n*n, 1)).reshape(n, n))
    right, eig = [e], [Q(1)]
    for j in range(1, 4):
        v = coeff[j]*e
        for i in range(1, j):
            v += (coeff[i]-eig[i]*I)*right[j-i]
        eig.append((pi*v)[0])
        right.append((I-K+e*pi).inv()*(v-eig[j]*e))
    # The tilt determinant must vanish at the reciprocal root to order four.
    s, t = sp.symbols("s t")
    det = (t*(B+s*I)-U-t**2*D).det(method="domain-ge")
    pole = sum(c*s**j for j, c in enumerate(eig))
    # t here represents k=1/z, the inverse of the generating-function pole.
    require(sp.Poly(det.subs(t, pole), s).rem(sp.Poly(s**4, s)).is_zero, "root series")
    # Compare the coefficients of the pole to those obtained from the
    # denominator of the actual cumulative generating function.
    Kseries = sum((coeff[j]*s**j for j in range(4)), sp.zeros(n))
    passage = (t*I-Kseries).det(method="domain-ge")
    require(sp.Poly(passage.subs(t, pole), s).rem(sp.Poly(s**4, s)).is_zero, "pole series")
    require(sp.diff(passage, t).subs({s: 0, t: 1}) != 0, "simple pole")
    print(f"PASS  period {p}, passage and tilt series through order three")


def sign_product():
    """Symbolically eliminate both signs in a two-landing, period-one example."""
    K = sp.Matrix([[Q(3, 4), Q(1, 4)], [Q(2, 5), Q(3, 5)]])
    H = sp.Matrix([[1, -Q(1, 8)], [-Q(1, 8), Q(6, 5)]])
    a = Q(1, 4)
    U = H*K
    D = a*a*U.T
    B = H+D*K
    require(min(U) > 0 and B[1, 0] == B[0, 1] < 0, "positive rates")
    s, x, y, c, d = sp.symbols("s x y c d")
    A, rhs = raw_system(B+s*sp.eye(2), U, D, [1, c, d])
    pivots = list(A.subs({c: -K.trace(), d: K.det(), s: 0}).T.rref()[1])
    block = A.extract(pivots, range(4))
    denom = block.det(method="domain-ge")
    block[:, 0] = rhs.extract(pivots, [0])
    num = block.det(method="domain-ge")
    diff = sp.Poly(num-denom, s, c, d)
    require(max(j+k for i, j, k in diff.monoms()) <= 3, "Cramer degree")
    # Y is the cleared numerator for h_1(s) - h_1(0) from a specified landing.
    W = (x+1)*(y+1)
    first = -2*(x*y-1)/a
    second = (x-1)*(y-1)/a**2
    Y = sp.Poly(sum(v*s**i*W**(3-j-k)*first**j*second**k
                    for (i, j, k), v in diff.terms()), s, x, y)
    require(Y.degree(x) <= 3 and Y.degree(y) <= 3, "lift degree")
    require(Y.as_expr().subs({s: 0, x: (1+a)/(1-a), y: (1+a*K.det())/(1-a*K.det())}) == 0,
            "physical root")
    all_signs = sp.prod(sp.Poly(Y.as_expr().subs({x: i*x, y: j*y}), s, x, y)
                        for i, j in product((-1, 1), repeat=2))
    require(all(j % 2 == k % 2 == 0 for i, j, k in all_signs.monoms()), "even powers")
    require(all_signs == sp.Poly(all_signs.as_expr().xreplace({x: y, y: x}), s, x, y),
            "symmetric product")
    phi = sp.Poly(((x*x-1)*(B+s*sp.eye(2))-a*(x+1)**2*U-(x-1)**2*D/a).det(), x)
    lead, add, fund = (sp.Poly(v, s) for v in (phi.nth(4), -phi.nth(2), phi.nth(0)))
    require(phi.nth(1) == phi.nth(3) == 0 and lead.eval(0) != 0, "Cayley transform")
    # Clear lead**6. A pair of symmetric terms reduces to a power sum
    # times a power of the product of the two squared roots.
    sums = [sp.Poly(2, s), add]
    for i in range(2, 7):
        sums.append(add*sums[-1]-fund*lead*sums[-2])
    out = sp.Poly(0, s)
    for (i, j, k), coeff in all_signs.terms():
        if j < k:
            continue
        j, k = j//2, k//2
        out += (sp.Poly(coeff*s**i, s)*fund**k*lead**(6-j)
                *(sums[j-k] if j != k else 1))
    require(not out.is_zero and out.eval(0) == 0 and out.degree() <= 4*4+6*2, "norm bound")
    print(f"PASS  exact spectral sign product, degree {out.degree()} with bound 28")


def lower_bound():
    """Derivative lists for the one-phase renewal family."""
    for d in range(10):
        rows = []
        for z, count in [(Q(0), d+1), (Q(1, 3), d//2), (Q(5, 2), d-d//2)]:
            for k in range(count):
                row = [int(k == 0)]
                for i in range(d):
                    v = Q(i+2, 3)
                    coeff = (-v)**k/(1+v*z)**(k+1)
                    row += [coeff, coeff*(k/v-(k+1)*z/(1+v*z))]
                rows.append(row)
        require(sp.Matrix(rows).det() != 0, "Hermite matrix")
    print("PASS  10 one-landing response Jacobians, including repeated positive nodes")


if __name__ == "__main__":
    resultant_checks()
    passage_checks()
    for period in (1, 2):
        series_checks(period)
    sign_product()
    lower_bound()
