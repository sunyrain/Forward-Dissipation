"""Verify Independent-Half.tex with SymPy and mpmath.

The algebra, isolating intervals, signs, residue enclosures and positive
budgets use exact arithmetic. The numerical check constructs rates from
individual branches, then solves first-jump equations on the raw graph.
Pass --rates P to print the nonconstant model for any period P >= 2.
"""
import argparse
from collections import deque
from functools import lru_cache
from math import isqrt, prod

import sympy as sp
from mpmath import mp

Q = sp.Rational
s, x = sp.symbols("s x")
b, gamma = Q(11, 10), Q(123, 125)
c = b+1
H, W, J = s+1, s+b, s+gamma
N = s**2+2*c*s+c+1
T = N/H
disc = T**2-4*c
weights = (H**2/(W*J), H/J)
# The order of the links is F, G, B0, B1.
tail, head = (0, 1, 0, 1), (1, 0, 0, 1)
ratio = (2*c**2, 2*b*c**2, c**3, c**3)
B = x**3
F = x**2*((s+2*b-1)*x-b+1)/W
G = x**2*(H*x+b-1)/W
laws = F, G, B, B

PF = 500*s**5+4800*s**4+15860*s**3+23704*s**2+16494*s+4351
PG = 50*s**3+370*s**2+722*s+391
PB = 100*s**4+840*s**3+2174*s**2+2184*s+751
polys = tuple(sp.Poly(p, s) for p in (PF, PG, PB))
d = (PF/(500*H**2*W), PG/(50*W), PB/(100*H**2), PB/(100*H**2))
a = (-c*((s+2*b-1)*T-b+1)/W, -c*(N+b-1)/W, -c*T, -c*T)
M = tuple(sp.factor(T/2+u/v) for u, v in zip(a, d))
# R is sqrt(ratio) times base. The forward transfer is ratio times base.
base = tuple(sp.factor(weights[j]/v) for j, v in zip(head, d))
ends = tuple((sp.factor(weights[i]*m), sp.factor(weights[j]*m))
             for i, j, m in zip(tail, head, M))

# Polynomial index 0,1,2 or an exact rational pole at gamma or b.
# Integer endpoints are lower bounds in units of 10^-12. The last four
# columns enclose 10^5 times the cross residues to within one unit.
TABLE = (
    (0, 863291866054,   11871,       0,      0,       0),
    (2, 884566050954,       0,       0,   7680,   14333),
    (1, 925957562435,       0,    8894,      0,       0),
    (0, 971229133034,   -1048,       0,      0,       0),
    (2, 972799023838,       0,       0,   -400,   -1873),
    (3, gamma,            159,    -451,     47,     344),
    (4, b,                  0,       0,  -3493,       0),
    (0, 1148777407467,  -2075,       0,      0,       0),
    (1, 1811189908479,      0,   98156,      0,       0),
    (2, 1866296274426,      0,       0, 102846,   90974),
    (0, 1926073399651,  94845,       0,      0,       0),
    (1, 4662852529084,      0, -106598,      0,       0),
    (2, 4676338650780,      0,       0,-106679, -103777),
    (0, 4690628193791,-103753,       0,      0,       0),
)
common = sp.Poly(PF*PG*PB*J*W, s, domain=sp.QQ)


def require(test, description):
    if not test:
        raise ArithmeticError(description)


@lru_cache(maxsize=None)
def numden(expr):
    return tuple(sp.Poly(t, s, domain=sp.QQ) for t in sp.fraction(sp.cancel(expr)))


def identities():
    require(sp.cancel(F+G-2*B) == 0, "agreement at a single replacement")
    require(sp.cancel(G-F-2*(b-1)*x**2*(1-x)/W) == 0, "nontrivial split")
    require(c**6/(ratio[0]*ratio[1]) == Q(441, 440), "affinity gap")
    require(common.degree() == 14, "14 poles before cancellation")
    for k, y in enumerate(laws):
        # Work in Q(s)[x] and eliminate x^2, without choosing a sheet.
        rem = sp.rem(y-a[k]-d[k]*x, x**2-T*x+c, x)
        require(sp.cancel(rem) == 0, "quadratic reduction")
        require(y.subs({s: 0, x: 1}) == 1, "unit value")
        i, j = tail[k], head[k]
        norm = a[k]**2+a[k]*d[k]*T+c*d[k]**2
        require(sp.cancel(norm-ratio[k]*weights[j]/weights[i]) == 0,
                "oriented norm")
        left, right = ends[k]
        budget = left*right-ratio[k]*base[k]**2
        require(sp.cancel(budget-weights[i]*weights[j]*disc/4) == 0,
                "two-end budget")
        for value in (left, right, base[k]):
            u, v = numden(value)
            require(common.rem(v).is_zero, "all poles in the table")
            if value == base[k]:
                require(v.degree() == u.degree()+2, "zero residue sum")
            else:
                require(u.degree() == v.degree()+1 and 2*u.LC() == v.LC(),
                        "half of the terminal diagonal")
    for i in range(4):
        for j in range(4):
            if head[i] != tail[j]:
                continue
            A = ends[i][1]+ends[j][0]
            gap = A*laws[j]-ratio[j]*base[j]-base[i]*laws[i]*laws[j]
            require(sp.cancel(sp.rem(gap, x**2-T*x+c, x)) == 0,
                    "neighboring passage equation")
    print("PASS  four link reductions, eight adjacent pairs and all norm identities")


def times(U, V):
    vals = [u*v for u in U for v in V]
    return min(vals), max(vals)


def divide(U, V):
    require(V[0]*V[1] > 0, "interval denominator avoids zero")
    return times(U, (1/V[1], 1/V[0]))


def square_root(q):
    n = isqrt(int(sp.floor(10**40*q)))
    return Q(n, 10**20), Q(n+1, 10**20)


def evaluate(poly, box):
    # Bound each monomial separately, at the negative of this interval.
    lo = hi = 0
    for (j,), v in poly.terms():
        u, w = v*(-box[0])**j, v*(-box[1])**j
        lo += min(u, w)
        hi += max(u, w)
    return lo, hi


def residue(expr, box):
    u, v = numden(expr)
    return divide(evaluate(u, box), evaluate(v.diff(), box))


def certificate():
    boxes, hits = [], [0]*3
    for typ, number, *row in TABLE:
        if typ < 3:
            box = (Q(number, 10**12), Q(number+1, 10**12))
            poly = polys[typ]
            require(poly.eval(-box[0])*poly.eval(-box[1]) < 0, "isolated root")
            require((box[1] < 1 or box[0] > b), "same terminal signs")
            hits[typ] += 1
        else:
            box = (number, number)
            poly = sp.Poly(s+number, s)
            require(disc.subs(s, -number) > 0, "strict real budget")
        require(box[0] > (boxes[-1][1] if boxes else 0), "ordered poles")
        boxes.append(box)
        for k, value in enumerate(row):
            u, v = numden(base[k])
            if value:
                require(v.rem(poly).is_zero, "expected pole")
                lo, hi = times(square_root(ratio[k]), residue(base[k], box))
                require(value-1 < 10**5*lo <= 10**5*hi < value+1, "cross enclosure")
                if typ < 3:
                    # Verify the sign test for the end diagonal at this root.
                    u0, v0 = numden(a[k])
                    ca = divide(evaluate(u0, box), evaluate(v0, box))
                    require(times(ca, (lo, hi))[1] < 0, "intercept sign")
            else:
                require(sp.gcd(v, poly).degree() == 0, "exact zero")
            for diagonal in ends[k]:
                u, v = numden(diagonal)
                if v.rem(poly).is_zero:
                    require(residue(diagonal, box)[1] < 0, "available endpoint budget")
                else:
                    require(sp.gcd(v, poly).degree() == 0, "no diagonal residue")
            if typ >= 3:
                # At both rational poles check the exact determinant as well.
                def res(expr):
                    return sp.cancel((s+number)*expr).subs(s, -number)
                l, r = [-res(h) for h in ends[k]]
                require(min(l, r) >= 0 and l*r >= ratio[k]*res(base[k])**2,
                        "rational endpoint budgets")
                if value:
                    require(l*r > ratio[k]*res(base[k])**2, "strict surplus")
    require(hits == [5, 3, 4], "all roots accounted for")
    for k in range(4):
        active = [r[k+2] for r in TABLE if r[k+2]]
        for j in range(1, len(active)):
            require(sum(active[:j]) > j, "strictly positive proper prefix")
        require(active[-1] < 0, "last residue negative")
    print("PASS  12 polynomial roots, two rational poles, 56 residue enclosures or exact zeros")
    return boxes


def real(q):
    return mp.mpf(int(q.p))/int(q.q)


def poly_value(poly, z):
    return mp.polyval([real(c) for c in poly.all_coeffs()], z)


def templates(boxes):
    """Make four raw graphs. Each link has left/right terminals 0 and 1."""
    roots = []
    for row, (a0, a1) in zip(TABLE, boxes):
        if a0 == a1:
            roots.append(real(a0))
        else:
            poly = polys[row[0]]
            f = lambda z: poly_value(poly, -z)
            t = mp.findroot(f, (real(a0), real(a1)))
            require(real(a0) < t < real(a1), "numerical location")
            roots.append(t)
    graphs = []
    for k in range(4):
        edges, count = [], 2
        ell = mp.sqrt(real(ratio[k]))

        def branch(j, h, v):
            nonlocal count
            t, r = ratios[j], ratios[h]
            O = mp.matrix([[mp.sqrt(t), -mp.sqrt(r)],
                           [mp.sqrt(r), mp.sqrt(t)]])/mp.sqrt(t+r)
            A = O*mp.diag([roots[j], roots[h]])*O.T
            u, w = mp.sqrt(v*(t+r)), mp.sqrt(v*(1/t+1/r))
            a, b0 = mp.lu_solve(A, mp.matrix([u, w*ell]))
            require(min(a, b0, v, -A[0, 1]) > 0, "positive path")
            edges.extend([(0, count, u*a, u/a, 0),
                          (count, count+1, -A[0, 1]*b0/a, -A[0, 1]*a/b0, 0),
                          (count+1, 1, w*ell/b0, w*b0/ell, 1)])
            count += 2

        def get_residue(expr, j):
            u, v = numden(expr)
            if abs(poly_value(v, -roots[j])) > mp.mpf("1e-60"):
                return mp.mpf(0)
            return poly_value(u, -roots[j])/poly_value(v.diff(), -roots[j])

        cross, ratios, supply = [], {}, deque()
        for j, row in enumerate(TABLE):
            v = ell*get_residue(base[k], j)
            l, r = [-get_residue(a0, j) for a0 in ends[k]]
            if row[k+2]:
                t = ratios[j] = mp.sqrt(l/r)
                l -= abs(v)*t
                r -= abs(v)/t
            for i, value in enumerate((l, r)):
                if value > mp.mpf("1e-60"):
                    edges.append((i, count, value/roots[j], roots[j], 0))
                    count += 1
                else:
                    require(abs(value) < mp.mpf("1e-60"), "no overdraft")
            cross.append(v)
        # Conserve the exact zero sum up to roundoff in the final pair.
        require(abs(sum(cross)) < mp.mpf("1e-60"), "zero transfer at order 1/s")
        for j, value in enumerate(cross):
            if value > 0:
                supply.append([j, value])
            while value < -mp.mpf("1e-60"):
                i, u = supply[0]
                used = min(u, -value)
                branch(i, j, used)
                value += used
                supply[0][1] -= used
                if supply[0][1] < mp.mpf("1e-60"):
                    supply.popleft()
        require(sum(w for _, w in supply) < mp.mpf("1e-60"), "no unspent transfer")
        require(count-2 <= 14, "interior size")
        graphs.append((count, edges))
    return graphs


def sparse_word(p):
    require(p >= 2, "period at least two")
    m = p//2
    return [0]+[3]*(m-1)+[1]+[2]*(p-m-1)


def graph(word, links):
    size = p = len(word)
    edges = []
    for i, k in enumerate(word):
        require(tail[k] == head[word[i-1]], "cyclic terminal types")
        n, items = links[k]
        names = [i, (i+1) % p, *range(size, size+n-2)]
        size += n-2
        for u, v, a0, b0, e in items:
            edges.append((names[u], names[v], a0, b0, e))
    require(size <= 15*p, "total phase bound")
    return edges


def verify_graph(word, edges):
    """Rebuild the channel potentials and the open zero-count components."""
    p = len(word)
    n = max(max(i, j) for i, j, *_ in edges)+1
    adj, targets = [[] for _ in range(n)], set()
    for i, j, u, v, d in edges:
        require(min(u, v) > 0 and i != j, "no loop and positive rates")
        adj[i].append((j, u, v, d))
        adj[j].append((i, v, u, -d))
        if d:
            targets.add(j)
    require(targets == set(range(p)), "all and only the terminals are landings")
    affinity = sum(mp.log(real(ratio[k])) for k in word)/p
    seen, queue = {0: (0, mp.mpf(0))}, deque([0])
    while queue:
        i = queue.popleft()
        phase, potential = seen[i]
        for j, u, v, e in adj[i]:
            a0 = (phase+e) % p
            b0 = potential + mp.log(u/v) - affinity*e
            if j not in seen:
                seen[j] = (a0, b0)
                queue.append(j)
            old, val = seen[j]
            require(a0 == old and abs(b0-val) < mp.mpf("1e-60"), "walk identity")
    require(len(seen) == n and all(seen[i][0] == i for i in range(p)), "connected")
    phases = [[i for i in range(n) if seen[i][0] == j] for j in range(p)]
    return adj, phases


def raw_solve(word, adj, phases, z):
    """Solve the first-jump equations, using the unique target of each residue."""
    p = len(word)
    n = len(adj)
    starts, backs = [0]*n, [0]*n
    neg = []
    for i, group in enumerate(phases):
        local = {v: j for j, v in enumerate(group)}
        require(group[0] == i, "terminal first")
        M = mp.zeros(len(group))
        Y = mp.zeros(len(group), 2)
        Y[0, 1] = 1
        for j, v in enumerate(group):
            M[j, j] = z+sum(u for _, u, _, _ in adj[v])
            for w, u, _, d in adj[v]:
                if d == 0:
                    M[j, local[w]] -= u
                elif d == 1:
                    require(w == (i+1) % p, "next terminal")
                    Y[j, 0] += u
                else:
                    require(v == i, "backward exit at terminal")
                    neg.append((v, w, u))
        A = M**-1 * Y
        for j, v in enumerate(group):
            starts[v], backs[v] = A[j, 0], A[j, 1]
    K = [0]*n
    for _ in range(5000):
        back = [0]*p
        for i, v, a0 in neg:
            back[i] += a0*K[v]*K[i]
        nxt = [0]*n
        for i, group in enumerate(phases):
            for j in group:
                nxt[j] = starts[j]+backs[j]*back[i]
        if max(abs(u-v) for u, v in zip(nxt, K)) < mp.mpf("1e-63"):
            break
        K = nxt
    else:
        raise ArithmeticError("nonconvergence of first-jump iteration")
    # Substitute into every original first-jump equation.
    err = mp.mpf(0)
    for i, row in enumerate(adj):
        lhs = (z+sum(u for _, u, _, _ in row))*K[i]
        rhs = sum(u*(1 if d == 1 else K[j] if d == 0 else K[j]*K[i])
                  for j, u, _, d in row)
        err = max(err, abs(lhs-rhs))
    b1, c1 = real(b), real(c)
    T0 = z+c1+1+(b1-1)*z/(z+1)
    X = 2*c1/(T0+mp.sqrt(T0**2-4*c1))
    base0 = X**3
    A0 = X**2*(b1-1)*(1-X)/(z+b1)
    pred = (base0-A0, base0+A0, base0, base0)
    err = max(err, max(abs(K[i]-pred[k]) for i, k in enumerate(word)))
    if 0 in word:
        m = p//2
        def total(j):
            return sum(mp.fprod(K[(i+h) % p] for h in range(j)) for i in range(p))/p
        factor = 2 if p % 2 == 0 else 1
        err = max(err, abs(total(m)-base0**m),
                  abs(total(m+1)-base0**(m+1)+factor*A0**2*base0**(m-1)/p))
        if z:
            require(total(m+1) < base0**(m+1), "next total separates")
    require(err < mp.mpf("1e-55"), "raw passage residual or law discrepancy")
    return err


def selections():
    count = missed = 0
    for p in range(1, 11):
        for mask in range(1, 1 << (p+1)):
            S = [j for j in range(p+1) if (mask >> j) & 1]
            lags = {(i-j) % p for i in S for j in S if i != j}
            covered = 0 in lags or len(lags) == p-1
            # Check the finite criterion by exhausting both orientations
            # of all nonzero separations, with distinct formal test values.
            for h in range(1, p):
                x = [-1 if i == 0 else int(i == h) for i in range(p)]
                c = [sum(x[i]*x[(i+a) % p] for i in range(p)) for a in range(p)]
                invisible = not any(c[a] for a in lags)
                require(invisible == (0 not in lags and h not in lags), "pair test")
                if invisible:
                    total = sum(prod((5+j)+(1+2*j)*x[(i+j) % p] for j in S)
                                for i in range(p))
                    require(total == p*prod(5+j for j in S), "separate arguments")
                    missed += 1
                require(not (invisible and covered), "covered sampling set")
            count += 1
    print(f"PASS  {count:,} selections, {missed:,} joint laws at missed separations")


def windows():
    placements = 0
    for p in range(2, 161):
        m = p//2
        w = sparse_word(p)
        deviations = [(-1, 1, 0, 0)[k] for k in w]
        # For each start every term in the multilinear expansion of degree
        # at least two vanishes. The linear terms cancel at each separate slot.
        assert all(sum(deviations[h:]+deviations[:h]) == 0 for h in range(m))
        assert all(sum(bool(a) for a in (deviations*2)[i:i+m]) <= 1 for i in range(p))
        hits = sum(deviations[i]*deviations[(i+m) % p] for i in range(p))
        assert hits == (-2 if p % 2 == 0 else -1)
        placements += m*p
    print(f"PASS  {placements:,} window positions for periods 2 through 160")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rates", type=int, metavar="P", help="print rates for a sparse model")
    args = parser.parse_args()
    identities()
    boxes = certificate()
    selections()
    windows()
    with mp.workdps(90):
        links = templates(boxes)
        error, count = mp.mpf(0), 0
        # Exercise all eight admissible junctions and a period-one quotient.
        for w in ([2], sparse_word(2), sparse_word(3), sparse_word(6), sparse_word(9)):
            edges = graph(w, links)
            adj, phases = verify_graph(w, edges)
            for z in (mp.mpf(0), mp.mpf("0.25"), mp.mpf(5)):
                error = max(error, raw_solve(w, adj, phases, z))
                count += 1
        print(f"PASS  {count} raw passage solves at 90 digits, max error {mp.nstr(error, 3)}")
        if args.rates is not None:
            edges = graph(sparse_word(args.rates), links)
            print("i,j,forward,reverse,count")
            for i, j, f, r, c0 in edges:
                print(f"{i},{j},{mp.nstr(f, 24)},{mp.nstr(r, 24)},{c0}")


if __name__ == "__main__":
    main()
