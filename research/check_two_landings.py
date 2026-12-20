"""Check Two-Landings.tex with Python 3.12, SymPy 1.14 and mpmath 1.3.

The polynomial identities and the sign certificate use exact arithmetic.
The last part independently rebuilds the raw rates to high precision.
"""
import argparse
from collections import deque
from math import isqrt

import sympy as sp
from mpmath import mp

Q = sp.Rational
s, x, b = sp.symbols("s x b")
BETA = Q(11, 10)
GAMMA = Q(123, 125)
L = b+1
H, W, R = s+1, s+b, s+2*b+1
N = s**2+2*L*s+L+1
C = s**3+(4*b+1)*s**2+(4*b**2+2*b+1)*s+2*b**2+2*b-1
D = sp.expand(R*C*N-L*H*(C+H*(s+2*b-1)*R))
P = W*(s+GAMMA)*R*C
J, K = H**2*W**2*R, H*W*C
F = x*((s+2*b-1)*x-b+1)
G = x*(H*x+b-1)
ALPHA = 1/(2*L)
DELTA = 1/(2*b*L)

# Positive poles are indexed by lambda, with Laurent denominator s+lambda.
# The cubic isolating intervals are [z,z+1]*10^(-12).
INTERVALS = (946228365104, GAMMA, BETA, 1162317596719, Q(16, 5), 3291454038176)
TABLE = ((281, 805, 476, 0),
         (100, 722, -39, 155),
         (948, 0, 0, 0),
         (662, 254, -410, 0),
         (21841, 20848, 0, 21339),
         (20929, 20016, 20467, 0))


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def exact_checks():
    polynomial = H*x**2-N*x+L*H
    require(sp.expand(F+G-2*W*x*x) == 0, "equal mean of transforms")
    require(sp.expand(F-G-2*(b-1)*x*(x-1)) == 0, "strict difference")
    for lhs in (H*D*W*F-2*L*J*W**2-K*F*G,
                W*D*W*G-2*b*L*K*W**2-J*F*G):
        require(sp.rem(lhs, polynomial, x) == 0, "physical passage equation")
    gap = H*W*D**2-2*L*J**2-2*b*L*K**2
    require(sp.rem(gap, R*C, s) == 0, "saturated residue budgets")
    require(sp.expand(L**2-4*b-(b-1)**2) == 0, "cost contrast")
    print("PASS  identities in the free parameter, both passage equations and pole budgets")


def specialized(poly):
    return sp.Poly(sp.expand(poly.subs(b, BETA)), s)


def product_interval(a, b):
    vals = [x*y for x in a for y in b]
    return min(vals), max(vals)


def divide_interval(a, b):
    require(b[0]*b[1] > 0, "denominator away from zero")
    return product_interval(a, (1/b[1], 1/b[0]))


def root_interval(a):
    scale = 10**20
    m = isqrt(int(sp.floor(a*scale**2)))
    return Q(m, scale), Q(m+1, scale)


def evaluate(poly, bounds):
    # Bound P(-lambda) term by term on a positive rational interval.
    lo, hi = bounds
    lower = upper = Q(0)
    for (j,), c in poly.terms():
        a, b = c*(-lo)**j, c*(-hi)**j
        lower += min(a, b)
        upper += max(a, b)
    return lower, upper


def certificate():
    cubic = specialized(C)
    deriv = specialized(P).diff()
    numerators = [specialized(t) for t in (-H*D, -W*D, J/ALPHA, K/DELTA)]
    factors = [(1, 1), (1, 1),
               root_interval(ALPHA.subs(b, BETA)), root_interval(DELTA.subs(b, BETA))]
    boxes = []
    for idx, node in enumerate(INTERVALS):
        if isinstance(node, int):
            box = (Q(node, 10**12), Q(node+1, 10**12))
            require(cubic.eval(-box[0])*cubic.eval(-box[1]) < 0, "cubic root")
            vanishing = cubic
        else:
            box = (node, node)
            vanishing = sp.Poly(s+node, s)
        require(box[0] > (boxes[-1][1] if boxes else 0), "ordered distinct roots")
        boxes.append(box)
        denom = evaluate(deriv, box)
        for num, mult, val in zip(numerators, factors, TABLE[idx]):
            if val == 0:
                require(num.rem(vanishing).is_zero, "exact zero")
            else:
                lo, hi = product_interval(mult, divide_interval(evaluate(num, box), denom))
                require(val-1 < 10000*lo <= 10000*hi < val+1, "printed enclosure")
    a, d, u, v = zip(*TABLE)
    require(min(a) > 1 and min(x for x in d if x) > 1, "positive budgets")
    require((a[1]-1)*(d[1]-1) > (abs(u[1])+v[1]+2)**2, "slack at gamma")
    require(u[0]+u[1]+u[3] > 3, "pair both negative residues")
    print("PASS  6 disjoint poles, 24 rational enclosures or exact zeros, both sign tests")
    return boxes


def real(t):
    return mp.mpf(int(t.p))/int(t.q)


def poly(poly_num):
    values = [real(c) for c in specialized(poly_num).all_coeffs()]
    return lambda x: mp.polyval(values, x)


def physical_graph(boxes):
    """Return (source, target, forward rate, reverse rate, count) pairs."""
    roots = []
    cubic = poly(C)
    for lo, hi in boxes:
        y = real(lo) if lo == hi else mp.findroot(lambda u: cubic(-u), (real(lo), real(hi)))
        require(real(lo) <= y <= real(hi), "selected root")
        roots.append(y)

    def residues(expr):
        num, den = poly(expr), poly(sp.diff(P, s))
        return [num(-u)/den(-u) for u in roots]

    alpha, delta = [real(t.subs(b, BETA)) for t in (ALPHA, DELTA)]
    a, d = residues(-H*D), residues(-W*D)
    u = [mp.sqrt(alpha)*t for t in residues(J/ALPHA)]
    v = [mp.sqrt(delta)*t for t in residues(K/DELTA)]
    # We use only the entries certified to be nonzero.
    ratio = [mp.sqrt(a[i]/d[i]) if i != 2 else None for i in range(6)]
    edges, next_node = [], 2

    def branch(left, right, inverse, i, value, j=None):
        nonlocal next_node
        require(value > 0, "positive spectral weight")
        si = ratio[i] if left == 0 else 1/ratio[i]
        if j is None:
            M = mp.matrix([[roots[i]]])
            p, q = mp.sqrt(value*si), mp.sqrt(value/si)
        else:
            sj = ratio[j] if left == 0 else 1/ratio[j]
            O = mp.matrix([[mp.sqrt(si), -mp.sqrt(sj)],
                           [mp.sqrt(sj), mp.sqrt(si)]])/mp.sqrt(si+sj)
            M = O*mp.diag([roots[i], roots[j]])*O.T
            p, q = mp.sqrt(value*(si+sj)), mp.sqrt(value*(1/si+1/sj))
        r = 1/mp.sqrt(inverse)
        y = mp.zeros(M.rows, 1)
        y[0] += p
        y[M.rows-1] += q*r
        h = mp.lu_solve(M, y)
        first, last = next_node, next_node+M.rows-1
        edges.append((left, first, p*h[0], p/h[0], 0))
        if j is not None:
            c = -M[0, 1]
            edges.append((first, last, c*h[1]/h[0], c*h[0]/h[1], 0))
        edges.append((last, right, q*r/h[M.rows-1], q*h[M.rows-1]/r, 1))
        next_node += M.rows

    branch(0, 1, alpha, 0, -u[1], 1)
    branch(0, 1, alpha, 0, -u[3], 3)
    branch(0, 1, alpha, 0, u[0]+u[1]+u[3])
    branch(0, 1, alpha, 5, u[5])
    branch(1, 0, delta, 1, v[1])
    branch(1, 0, delta, 4, v[4])
    used = -u[1]+v[1]
    for endpoint, i, weight in ((0, 1, a[1]-used*ratio[1]),
                                (1, 1, d[1]-used/ratio[1]), (0, 2, a[2])):
        edges.append((endpoint, next_node, weight/roots[i], roots[i], 0))
        next_node += 1
    require(next_node == 13 and len(edges) == 17, "network size")
    return edges


def numerical_check(edges):
    n = 13
    U, D, Z, V = (mp.zeros(n) for _ in range(4))
    neighbors = [[] for _ in range(n)]
    landings = set()
    for i, j, a, d, k in edges:
        require(min(a, d) > 0, "positive raw rates")
        V[i, i] += a
        V[j, j] += d
        if k:
            landings.add(j)
            U[i, j] += a
            D[j, i] += d
        else:
            Z[i, j] += a
            Z[j, i] += d
        neighbors[i].append((j, a/d, k))
        neighbors[j].append((i, d/a, -k))
    require(landings == {0, 1}, "exactly two landing states")
    b = real(BETA)
    L = b+1
    cost = mp.log(2*L*mp.sqrt(b))
    seen, queue = {0: mp.mpf(0)}, deque([0])
    while queue:
        i = queue.popleft()
        for j, r, k in neighbors[i]:
            val = seen[i]+k*cost-mp.log(r)
            if j not in seen:
                seen[j] = val
                queue.append(j)
            require(abs(seen[j]-val) < mp.mpf("1e-68"), "path potential")
    require(len(seen) == n, "connected network")
    error = mp.mpf(0)
    for s in (mp.mpf(0), mp.mpf("0.125"), mp.mpf(1), mp.mpf(7)):
        B = s*mp.eye(n)+V-Z
        T = (s**2+2*L*s+L+1)/(s+1)
        x = 2*L/(T+mp.sqrt(T**2-4*L))
        f = x*((s+2*b-1)*x-b+1)/(s+b)
        g = x*((s+1)*x+b-1)/(s+b)
        # Independent physical solution by monotone first-jump iteration.
        start, back = B**-1*U[:, :2], B**-1*D
        K = mp.zeros(n, 2)
        for _ in range(5000):
            nxt = start+back*K*K[:2, :]
            if mp.norm(nxt-K, mp.inf) < mp.mpf("1e-72"):
                break
            K = nxt
        else:
            raise ArithmeticError("first-jump iteration")
        error = max(error, mp.norm(K[:2, :]-mp.matrix([[0, f], [g, 0]]), mp.inf),
                    mp.norm(B*K-U[:, :2]-D*K*K[:2, :], mp.inf),
                    abs(sum(K[:2, :])/2-x**2))
        if s:
            require(f*g < x**4, "strict second-turn distinction")
    require(error < mp.mpf("1e-66"), "passage verification")
    print(f"PASS  13 phases, 17 positive rate pairs, four raw matrix solves, error {mp.nstr(error, 3)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rates", action="store_true", help="print the constructed rates")
    args = parser.parse_args()
    exact_checks()
    boxes = certificate()
    with mp.workdps(90):
        edges = physical_graph(boxes)
        numerical_check(edges)
        if args.rates:
            print("i,j,forward,reverse,count")
            for i, j, f, r, c in edges:
                print(f"{i},{j},{mp.nstr(f, 24)},{mp.nstr(r, 24)},{c}")


if __name__ == "__main__":
    main()
