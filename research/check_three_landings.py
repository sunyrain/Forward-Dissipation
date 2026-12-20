"""Exact checks for Three-Landings.tex with Python 3.12 and SymPy 1.14.

The symbolic identities are separate from the analytic continuation and
Stieltjes arguments. The last test uses only the rates of a three-cycle.
"""
from itertools import combinations
import sympy as sp

Q = sp.Rational
w = sp.sqrt(3)
s = sp.Symbol("s")


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def zero(expr, name):
    require(sp.expand(expr) == 0, name)


def turn(c, d):
    return (-(c+w*d)/2, (w*c-d)/2)


def vectors(c, d):
    return (sp.Matrix([1, 2*u, 2*v])
            for u, v in ((c, d), turn(c, d), turn(*turn(c, d))))


def tensor_checks():
    f, x, y, a, b, h = sp.symbols("f x y a b h")
    t = sp.Symbol("t")
    c, d = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    rows = tuple(vectors(c, d))
    mean = sp.Matrix([1, 0, 0])
    require((sum(rows, sp.zeros(3, 1))/3-mean).applyfunc(sp.cancel).is_zero_matrix,
            "conditional means")
    M = sum((r*q.T for r, q in zip(rows, rows[1:]+rows[:1])), sp.zeros(3))/3
    W = sp.Matrix([[1, 0, 0], [0, -1, w], [0, -w, -1]])
    require((M-W).applyfunc(sp.cancel).is_zero_matrix, "joint tensor and orientation")
    triple = sp.prod(row.dot([f, x, y]) for row in rows)
    form = (f**3-3*f*(x*x+y*y)
            + 2*(x**3-3*x*y*y)*(c**3-3*c*d*d)
            + 2*(3*x*x*y-y**3)*(3*c*c*d-d**3))
    require(sp.cancel(triple-form) == 0, "rotated product")
    zero(-(x-w*y)*(a-w*b)+2*y*(b-w*a) - (-x*a-y*b+w*(x*b-y*a)),
         "period-two residual")
    poly = f*f-x*x-2*w*x*y+y*y
    zero(poly-((f+(x-w*y))*(f-(x-w*y))+4*y*(y-w*x)), "period-two total")
    coords = [(a+b+h)/3, (2*a-b-h)/6, (b-h)/(2*w)]
    zero(poly.subs(dict(zip((f, x, y), coords)))-(2*a*h+b*b)/3, "aligned case")
    print("PASS  tensor, product, sign and alignment identities for a free angle")


def rational_checks():
    # M(l) = a+b*l+c*l^2. A resultant removes the three scalar labels.
    a, b, c, t, l = sp.symbols("a b c t l")
    product = sp.resultant(l**3-3*l-t, a+b*l+c*l*l, l)
    zero(product - ((a+2*c)**3 - 3*(a+2*c)*(b*b+c*c+b*c*t)
                    + b**3*t + c**3*(t*t-2) + 6*b*b*c + 3*b*c*c*t),
         "norm over the three labels")
    count = 0
    e = sp.eye(3)
    for n in range(-9, 10):
        for m in range(1, 10):
            t = Q(n, m)
            if not t:
                continue
            u, v = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            # Rotate about (1,1,1). Rational half angles avoid the exceptional
            # rotations by a nonzero multiple of 120 degrees.
            J = sp.ones(3)/3
            K = sp.Matrix([[0, -1, 1], [1, 0, -1], [-1, 1, 0]])/w
            R = J+u*(e-J)+v*K
            B = e.col_join(R)
            for subset in combinations(range(6), 3):
                require(sp.expand(B[list(subset), :].det()) != 0, "independent triple")
                count += 1
    print(f"PASS  cubic norm and {count} nonzero minors for two rotated frames")


def projection_checks():
    # Work in a rational parametrization of the unit circle.
    q = sp.Symbol("q")
    c, d = (1-q*q)/(1+q*q), 2*q/(1+q*q)
    mat = sp.Matrix([[1, 0, 0], [0, -1, -w], [0, -w, 1]])
    v = sp.Matrix([1, 2*c, 2*d])
    require(sp.cancel((v.T*mat.inv()*v)[0]-2*d*(d-w*c)) == 0, "dual conic")
    require(sp.cancel((v.T*sp.Matrix([1, -1, 0]))[0]-(1-2*c)) == 0,
            "projection centre")
    # At each pole one side meets the conic. It cannot kill two labels
    # from either triple. The other side can kill at most two in total.
    # Include all nonnegative order distributions up to m=2.
    count = 0
    for m in (1, 2):
        n = 3*m
        patterns = []
        for i in range(3):
            for j in range(n+1):
                if j == 0 and i:
                    continue
                for a in range(n-j+1):
                    for b in range(n-j-a+1):
                        right = (a, b, n-j-a-b)
                        if (j and right[i]) or sum(bool(x) for x in right) > 2:
                            continue
                        patterns.append((j, right))
        for j, v in patterns:
            for k, u in patterns:
                orders = [x for x in v+u if x]
                if len(orders) > 2:
                    continue
                if max(j, k) <= m:
                    require(len(orders) == 2 and min(orders) >= 2*m,
                            "two high orders after projection")
                else:
                    require(min(2*m, max(j, k)) > m, "one high order on the conic")
                count += 1
    for e in range(1, 65):
        for d in range(2*e, 2*e+64):
            require(2*e-2 < d, "total ramification bound")
    print(f"PASS  conic, {count} local order patterns and 4096 degree bounds")



def mixed_checks():
    # A right passage (u) to a mixed pair, then (v) back to the singleton.
    # The matrix R implements an arbitrary nondegenerate latent split.
    a, b, c, h, k = sp.symbols("a b c h k")
    R = sp.Matrix([[h-k, 1-h+k], [k, -k]])
    require(sp.expand(R.det()) == -k, "invertible basis")
    n = 2*(a-b)/(3*k)
    m = (2*a-b+2*c)/3
    v = sp.Matrix([m+(1-h)*n, m-h*n])
    w = sp.Matrix([(b+2*c)/3, 2*(a-b)/3])
    require((R*v-w).applyfunc(sp.expand).is_zero_matrix, "mixed return vector")
    zero((sp.Matrix([[b, c]])*w)[0]-(b*b+2*a*c)/3, "period-two total")
    T, z, f, D = sp.symbols("T z f D")
    zero((T+2)*(T+2*z)+2*(T+2*z)*(f-1) - (T+2*z)*(T+2*f),
         "weighted sum of the two matrix equations")
    C = 3*(2*D+1)
    poly = (T**3-C*T+4*D)**2-16*D*T**3
    zero(poly - 4*T**4*((C-T*T-4*D/T)**2/(4*T*T)-4*D/T),
         "quadratic discriminant")
    zero(sp.discriminant(poly, T)+2**28*3**6*D**6*(D-1)**2*(2*D+1)**3*(8*D+1),
         "sextic discriminant")

    # Independent full-line resolvent calculation. Use symmetric normalized
    # couplings U,V from a singleton to the next and previous mixed blocks.
    # M is the diagonal block of sI-L there. The two terminal Green entries
    # after eliminating every mixed pair are g (diagonal) and z*g (neighbor).
    count = 0
    for i in range(1, 17):
        for j in range(1, 5):
            U = sp.Matrix([i, 2+j])
            V = sp.Matrix([2, 3*i+j])
            M = sp.Matrix([[5+i+j, -1], [-1, 8+i+j]])
            inv = M.inv()
            p, q = inv*U, inv*V
            f, h = U.dot(p), U.dot(q)
            z = Q(j, 20+i)
            g = 1/(h*(1/z-z))
            B = inv+g*(p*p.T+q*q.T+z*(p*q.T+q*p.T))
            u = U/(f+h/z)
            require(u.dot(q+p*z) == z, "singleton period")
            require(B*u == g*z*(q+p/z), "mixed resolvent on the infinite line")
            count += 1
    print(f"PASS  two discriminants, mixed coordinates and {count} resolvent identities")



def generic_checks():
    # Test the two independent first-order directions and the cubic test.
    x, y, c, h, t = sp.symbols("x y c h t")
    b = 2*(x**3-3*x*y*y)
    e = 2*(3*x*x*y-y**3)
    p = 1-3*(x*x+y*y)+c*b+h*e
    q = 1-x*x-2*w*x*y+y*y
    p0 = p.subs({x: t, y: 0})
    jac = sp.Matrix([[sp.diff(k/p, var).subs({x: t, y: 0})
                      for var in (x, y)] for k in (b, e)])
    require(sp.cancel(jac.det()-36*t**4*(1-t*t)/p0**3) == 0, "projective rank")
    radial = (sp.diff(q, x)/q-Q(2, 3)*sp.diff(p, x)/p).subs({x: t, y: 0})
    require(sp.cancel(radial-2*t*(1+t*t-2*t*c)/((1-t*t)*p0)) == 0,
            "nonzero radial test")
    z = (y-1)/(1+2*x)
    require(sp.cancel(w*(1-y)/(4*x+1+y)+w*z/(2+z)) == 0, "alignment projection")
    m, n, delta, nu, eta = sp.symbols("m n delta nu eta")
    X = m-eta*nu/(4*delta)
    Y = -eta*nu/(4*w*delta)
    zero(6*delta**2*(n-4*Y*(Y-w*X)/eta)
         - (6*delta**2*n-6*delta*nu*m+nu**2*eta), "mixed derivative condition")

    count = 0
    T = sp.Matrix([[1, -1, 0], [0, 1, -1]])  # same kernel as the actual differential
    ones = sp.ones(3, 1)
    for a in range(2, 6):
        for b in range(2, 6):
            for c in range(2, 6):
                if a == b == c:
                    continue
                d = [a, b, c]
                L = sp.eye(3)
                for i in range(3):
                    L[i, i-1] = -Q((d[i]-1)*d[i-1], d[i-1]-1)
                require(L.det() == 1-a*b*c, "cyclic linear system")
                R = L.inv()
                v = T*R*ones
                require(v != sp.zeros(2, 1), "nontrivial shifted jet")
                slopes = []
                for j in range(3):
                    n = sp.eye(3)[:, j]
                    q = R*(n+t*ones).applyfunc(lambda u: u*u)
                    det = (T*n).row_join(T*q-t*T*n).det()
                    coeff = sp.expand(det).coeff(t, 2)
                    zero(coeff-(T*n).row_join(v).det(), "quadratic shift coefficient")
                    slopes.append(coeff)
                require(any(slopes), "nonzero determinant polynomial")
                count += 1
    print(f"PASS  radial, Jacobian, projection and residual tests, {count} embedded triples")


def holding_checks():
    # One singleton S, mixed targets Y and Z, and a neutral neighbor I of S.
    # Distinct paths S to Y and S to I to Z give a nonconstant entrance mix.
    count = 0
    for a, b, c in [(2, 1, 3), (1, 4, 2), (3, 5, 4), (4, 2, 5)]:
        U, D, Z = (sp.zeros(4) for _ in range(3))
        for i, j, rate in ((0, 1, a), (3, 2, b), (1, 0, 1), (2, 0, 2)):
            U[i, j] += rate
            D[j, i] += Q(rate, 2)
        Z[0, 3] = Z[3, 0] = c
        scale = sp.diag(*((U+D+Z)*sp.ones(4, 1))).inv()
        U, D, Z = scale*U, scale*D, scale*Z
        py = Q(a*(b+c), a*(b+c)+b*c)
        iy = Q(c, b+c)*py
        P = sp.Matrix([[0, py, 1-py, 0], [1, 0, 0, 0], [1, 0, 0, 0],
                       [0, iy, 1-iy, 0]])
        I = sp.eye(4)
        require((I-Z)*P == U+D*P*P, "passage probabilities")
        means = (I-Z-D*(I+P)).inv()
        require(means[:3, :3].det() != 0, "invertible landing restriction")
        # Differentiate the passage equation by solving for -K'(0), one
        # unit of mean holding time at each phase in turn.
        A = sp.kronecker_product(I-Z-D*P, I) - sp.kronecker_product(D, P.T)
        inverse = A.inv()
        for k in range(4):
            h = I[:, k]
            derivative = (inverse*(sp.diag(*h)*P).reshape(16, 1)).reshape(4, 4)
            require(derivative*sp.ones(4, 1) == means*h, "first-passage means")
            cov = derivative[0, 1]-py*(means*h)[0]
            require((cov == 0) == (k < 3), "terminal versus internal contribution")
            count += 1
    print(f"PASS  {count} differentiated first-passage systems for mixed residues")



def jet(poly):
    return sp.expand(sum(sp.expand(poly).coeff(s, k)*s**k for k in range(3)))


def inverse(t):
    v = t.subs(s, 0)
    return jet(1/v-(t-v)/v**2+(t-v)**2/v**3)


def cycle(u, rev):
    # The two roots of z^2-B*z+C=0 at zero, to second order.
    a = [s+u[i]+rev[i-1] for i in range(3)]
    B = sp.expand((sp.prod(a)-sum(u[i]*rev[i]*a[i-1] for i in range(3)))/sp.prod(rev))
    C = Q(sp.prod(u), sp.prod(rev))
    X = sp.Integer(1)
    for k in (1, 2):
        X += sp.expand(X*X-B*X+C).coeff(s, k)*s**k/(C-1)
    Z = jet(B-X)
    zero(jet(X*Z)-C, "two period roots")

    def scalar(z):
        f = [jet((u[i]*u[j]+rev[i-1]*a[j]*z)*inverse(a[i]*u[j]+rev[i-1]*rev[i]*z))
             for i in range(3) for j in [(i+1) % 3]]
        for i in range(3):
            zero(jet((a[i]-rev[i-1]*f[i-1])*f[i]-u[i]), "scalar recurrence")
        zero(jet(sp.prod(f))-z, "cycle product")
        return f

    f, g = scalar(X), scalar(Z)
    d = [a.subs(s, 0) for a in g]
    cof = [a[(i+1) % 3]*a[i-1]-u[(i+1) % 3]*rev[(i+1) % 3] for i in range(3)]
    for i in range(3):
        zero(jet(rev[i]*f[i]*g[i]*cof[(i+1) % 3]-u[i]*cof[i]), "cofactor quotient")

    def mean(v):
        return sum(v)/3

    D = mean(d)
    r2 = D*D-mean([d[i]*d[i-1] for i in range(3)])
    r = sp.sqrt(r2)
    require(r2 > 0, "nonzero spread")

    def recover(v):
        c = sum(d[i]*v[(i+1) % 3] for i in range(3))/3-D*mean(v)
        h = sum(d[i]*v[i-1] for i in range(3))/3-D*mean(v)
        return mean(v), -(c+h)/(2*r), (c-h)/(2*r*w)

    F, x, y = recover(f)
    G, p, v = recover(g)
    zero(sp.expand(p).coeff(s, 0)-r, "angular normalization")
    zero(sp.expand(v).coeff(s, 0), "orientation at zero")
    require(sp.expand(x).coeff(s, 1)*sp.expand(y).coeff(s, 2)
            != sp.expand(x).coeff(s, 2)*sp.expand(y).coeff(s, 1), "rank two")
    A = jet(F**3-3*F*(x*x+y*y))
    z = [jet(A*b) for b in (G**3-3*G*(p*p+v*v),
                             2*(p**3-3*p*v*v), 2*(3*p*p*v-v**3))]
    J = sp.Matrix([[q.coeff(s, k) for q in z] for k in (1, 2)])
    det = sp.expand(J[:, 1:].det())
    require(det != 0, "nonzero second-order test")
    c, h = (sp.simplify(j) for j in J[:, 1:].inv()*(-J[:, 0]))
    zero(c*c+h*h-1, "point on unit circle")
    zero(D**3-3*D*r2+2*c*r**3-C, "recovered affinity")
    flags = []
    for sign in (-1, 1):
        margin = sp.expand(v*(F+sign*x)-y*(G+sign*p)).coeff(s, 1)
        require(margin != 0, "exclude the two signs")
        flags.append(margin)
    print(f"PASS  rates {u} / {rev}, d={d}, D={D}, r^2={r2}, det={det}")
    print(f"      sign margins {flags}, cos {c}, sin {h}, product {C}")


if __name__ == "__main__":
    tensor_checks()
    rational_checks()
    projection_checks()
    mixed_checks()
    generic_checks()
    holding_checks()
    cycle([4, 4, 5], [5, 1, 1])
    cycle([2, 3, 5], [1, 1, 1])
