"""Symbolic checks for the examples in README.md. Requires SymPy."""
import sympy as sp

s, z, y = sp.symbols("s z y")
R = sp.Rational


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr, label):
    require(sp.cancel(expr) == 0, label)


def shortcut(u, c):
    """A period consists of four path edges and one direct edge across it."""
    n = 4
    rho = R(1, u**n)
    # y counts forward passage across a period. Build sI-L(y) from rates.
    mat = s * sp.eye(n)
    for i in range(n):
        j = (i + 1) % n
        mark = int(j == 0)
        mat[i, i] += u
        mat[i, j] -= u*y**mark
        mat[j, j] += 1
        mat[j, i] -= y**(-mark)
    mat[0, 0] += c*(1-y) + c*rho*(1-1/y)

    d = [1, s+u+1]
    for _ in range(2, n):
        d.append(sp.expand((s+u+1)*d[-1] - u*d[-2]))
    b = c*d[-1] + u**n
    p = (s+u+1+c*(1+rho))*d[-1] - 2*u*d[-2]
    zero(mat.det() - p + b*(y+rho/y), "raw tilted determinant")

    # Solve the first three Taylor equations at the physical branch phi(0)=1.
    h = sp.Integer(1)
    def residual():
        return sp.expand(b*(1+rho*h**2)-p*h)
    for i in range(1, 4):
        h += s**i * residual().coeff(s,i) / ((1-rho)*b.subs(s,0))
    require(all(residual().coeff(s,i) == 0 for i in range(4)), "Taylor recursion")
    mean = -h.coeff(s,1)
    var = 2*h.coeff(s,2) - mean**2
    third = -6*h.coeff(s,3) - 3*mean*var - mean**3
    return mean, var, third, 2*mean*third-3*var**2


def three_moments():
    mu, v, k3, det = shortcut(2, R(1,2))
    require((mu,v,k3,det) == (R(128,47), R(15232,47**2), R(4316032,47**3),
                               R(408862720,47**4)), "cumulants")
    bound = 12*mu**4/det
    require(bound == R(196608,24955) and bound > R(14,5)**2, "tree bound")
    require(sum(R(7,10)**k/sp.factorial(k) for k in range(5)) > 2, "log gap")
    require(shortcut(10,sp.Integer(4))[-1] < 0, "infeasible tree example")
    print("PASS  two tilted determinants, cubic jets and strict three-moment separation")


def ladder():
    a = z0 = R(1,2)
    t = z+1/z
    X = z*(z+a)/(1+a*z)
    # Eliminate the interior vertex before comparing the two terminal fluxes.
    k = sp.sqrt(1-a*a)
    raw = sp.Matrix([[t/2,-a,-k],[-a,t/2,-k],[-k,-k,t+2*a]])
    reduced = raw[:2,:2] - raw[:2,2:] * raw[2:,:2] / raw[2,2]
    H, C = reduced[0,0], -reduced[0,1]
    zero(H-C*(X+1/X)/2, "terminal equation")
    zero(C*(1/X-X)-(1/z-z), "matched flux")
    def norm(f):
        return f / f.subs(z,z0)
    zero((4*norm(X)+norm(z*X))/5-(norm(z*z)+norm(z))/2, "one-turn mixture")
    x0 = X.subs(z,z0)
    require(x0 == R(2,5) and (x0**5*z0)**2 != (z0**3)**5, "unequal affinities")
    # Check the physical generator directly at every kind of shared terminal.
    # Let its discounted solution be 1. The neighbours take values left,right.
    laplace = z + 1/z - R(5, 2)
    def interior(left, right):
        return (left + R(5, 2)*right)/(laplace + R(7, 2))
    for previous in (z, X):
        for following in (z, X):
            left, right = norm(previous), 1/norm(following)
            back = (left/2 if previous == z else
                    left/5 + R(3, 10)*interior(left, 1))
            front = (2*right if following == z else
                     R(5, 4)*right + R(3, 4)*interior(1, right))
            zero(laplace + R(5, 2) - back - front, "physical terminal equation")
    first, second = [norm(X)]*4 + [norm(z*X)], [norm(z*z), norm(z)]
    def two_turns(phases):
        return sum(u*v for u,v in zip(phases, phases[1:]+phases[:1])) / len(phases)
    gap = sp.factor(two_turns(first) - two_turns(second))
    zero(gap - 3*z**2*(2*z-1)**2*(4*z+5)/(4*(z+2)**2), "two-turn gap")
    zero(sp.diff(gap,z,2).subs(z,z0)/sp.diff(laplace,z).subs(z,z0)**2-R(14,75),
         "two-turn variance gap")
    print("PASS  rational rates at all four interfaces and strict two-turn separation")
    print("PASS  two-terminal Schur complement and identical single-turn transforms")


def physical_leaf():
    v, x, y, u, t, j = sp.symbols("v x y u t j")
    rate = v/(x*y)
    launch = rate*(v-y)*(x-v)/v**2
    inv = 1+s/rate+(launch/rate)*s/(s+1/v)
    zero(inv-(1+x*s)*(1+y*s)/(1+v*s), "dimensional leaf rates")
    q = -3+3*j*u-j*(j-1)*u**2/2
    zero(q.subs(u,2/j)-1-2/j, "right bracket")
    zero(1-2*j*u+j*(j-1)*u**2/2 + q - (j*u-2), "seed sign")
    # Direct polynomial recurrence, independent of the closed coefficient formula.
    g = [sp.Integer(1)]
    for n in range(1,46):
        top = sp.binomial(3,n)*(-1-u)**n if n <= 3 else 0
        g.append(sp.expand(top + sum((-1)**(a+1)*sp.binomial(3,a)*g[n-a]
                                     for a in range(1,min(n,3)+1))))
        if n >= 7:
            zero(g[-1] - u*q.subs(j,n-1), "seed coefficient recurrence")
    print("PASS  physical leaf rates, symbolic seed signs and coefficients j=6,...,44")


def seed():
    x, v, t = sp.symbols("x v t")
    phi = (1-v*t)**3/((1-x*t)*(1-t)**3)
    coeff = sp.series(phi,t,0,10).removeO().expand()
    h = [coeff.coeff(t,i) for i in range(10)]
    g = h[7]-x*h[6]
    v0 = R(6,5)
    zero(g+3*(v-2)*(v-1)*(5*v-6), "triangular factor")
    require(sp.diff(g,v).subs(v,v0) != 0, "simple v root")
    p = sp.Poly(h[6].subs(v,v0),x)
    require(p.eval(R(134,100)) < 0 < p.eval(R(135,100)), "isolating interval")
    require(p.count_roots(v0,sp.oo) == 1 and p.gcd(p.diff()).degree() == 0,
            "unique simple root above v")
    for n, expected in ((8,R(9,125)), (9,(9*x+17)/125)):
        remainder = sp.Poly(h[n].subs(v,v0),x).rem(p)
        zero(remainder.as_expr()-expected, "later test")
    print("PASS  m=3, d=1 limiting seed, transversality and later remainders")


if __name__ == "__main__":
    three_moments()
    ladder()
    physical_leaf()
    seed()
