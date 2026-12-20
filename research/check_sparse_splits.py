"""Exact local certificates and an independent numerical assembly for Sparse-Splits.tex.

Python 3.12, SymPy 1.14 and mpmath 1.3. Only the pole proof, identities
and combinatorial checks use exact arithmetic. The rate test is separate.
"""
from math import isqrt
from itertools import product

import sympy as sp
from mpmath import mp


Q = sp.Rational
s, x = sp.symbols("s x")
b, gam = Q(11, 10), Q(123, 125)
L, H, W = b+1, s+1, s+b
N = s*s+2*L*s+L+1
tau = N/H
imp = [H**2/(W*(s+gam)), H/(s+gam)]
eq = x*x-tau*x+L
F = x*((s+2*b-1)*x-b+1)/W
G = x*(H*x+b-1)/W

# First/last types, inverse ratio and proposed transform.
LINKS = {"F": (0, 1, 1/(2*L), F), "G": (1, 0, 1/(2*b*L), G)}
for k in range(2):
    for m in [3, 4]:
        LINKS["AB"[k]+str(m)] = (k, k, L**(-m), x**m)

# Marked lower pole endpoints, in units of 10^(-11).
CUBIC = [94622836510, 116231759671, 329145403817]
THREE = [88456605095, 97279902383, 186629627442, 467633865078]
FOUR = [75023442106, 95544768577, 97659611041,
        140037542573, 324455231422, 527279404277]
R = 2*b+1
# Columns are 10^5 times (-residue on the left, -residue on the right,
# symmetric cross residue). The neutral links have equal diagonal columns.
TABLE = {
    "F": [(CUBIC[0], 2815, 8050, 4760), (gam, 342, 2480, -392),
          (b, 4741, 0, 0), (CUBIC[1], 6619, 2541, -4101),
          (CUBIC[2], 209290, 200156, 204672)],
    "G": [(gam, 4743, 654, 1552), (b, 0, 4741, 0), (R, 208484, 218412, 213390)],
    "A3": [(THREE[0], 7680, 7680), (THREE[1], 400, -400), (gam, 313, 47),
           (b, 5889, -3493), (THREE[2], 102846, 102846), (THREE[3], 106679, -106679)],
    "B3": [(THREE[0], 14333, 14333), (THREE[1], 1873, -1873), (gam, 2271, 344),
           (THREE[2], 90974, 90974), (THREE[3], 103777, -103777)],
    "A4": [(FOUR[0], 15388, 15388), (FOUR[1], 983, -983), (FOUR[2], 171, 171),
           (gam, 310, -20), (b, 5255, -2267), (FOUR[3], 41439, 41439),
           (FOUR[4], 106995, -106995), (FOUR[5], 53266, 53266)],
    "B4": [(FOUR[0], 21549, 21549), (FOUR[1], 3189, -3189), (FOUR[2], 904, 904),
           (gam, 2249, -145), (FOUR[3], 31089, 31089),
           (FOUR[4], 102228, -102228), (FOUR[5], 52019, 52019)],
}


def linear(y):
    return sp.cancel(sp.rem(y, eq, x))


def response(name):
    a, c, ratio, y = LINKS[name]
    t = linear(y)
    v = sp.diff(t, x)
    u = 2*t.subs(x, 0)+tau*v
    norm = sp.cancel(t.subs(x, 0)**2+v*t.subs(x, 0)*tau+v**2*L)
    assert sp.cancel(ratio*norm-imp[c]/imp[a]) == 0
    left, right = [sp.cancel(imp[j]*u/(2*v)) for j in (a, c)]
    forward = sp.cancel(imp[c]/(ratio*v))
    assert sp.cancel(4*(left*right-ratio*forward**2)-imp[a]*imp[c]*(tau*tau-4*L)) == 0
    # The rational part and the odd part separately.
    assert linear((left-imp[a]*(2*x-tau)/2)*y-forward) == 0
    assert linear(right+imp[c]*(2*x-tau)/2-ratio*forward*y) == 0
    for part in (left, right):
        num, den = sp.fraction(part)
        assert sp.degree(sp.cancel(part-s/2).as_numer_denom()[0], s) <= sp.degree(den, s)
        assert sp.LC(num, s)*2 == sp.LC(den, s)
    num, den = sp.fraction(forward)
    # Vanishing sum of residues, and for fourth powers vanishing first moment.
    assert sp.degree(den, s)-sp.degree(num, s) == (1 if len(name) == 1 else int(name[1])-1)
    return left, right, forward


def mul(a, b):
    q = [u*v for u, v in product(a, b)]
    return min(q), max(q)


def evaluate(poly, box):
    lo = hi = 0
    for (j,), c in poly.terms():
        vec = [c*(-z)**j for z in box]
        lo += min(vec)
        hi += max(vec)
    return lo, hi


def shrink(poly, box):
    low, high = box
    sign = poly.eval(-low)
    assert sign*poly.eval(-high) < 0
    # Enclose the same unique root more tightly for monomial evaluation.
    for _ in range(55):
        mid = (low+high)/2
        if sign*poly.eval(-mid) > 0:
            low = mid
        else:
            high = mid
    assert poly.eval(-low)*poly.eval(-high) < 0
    return low, high


def tables(name):
    left, right, forward = response(name)
    ratio = LINKS[name][2]
    den = sp.Poly(1, s)
    for z in [left, right, forward]:
        den = sp.lcm(den, sp.Poly(sp.denom(z), s)).monic()
    coeff = [sp.Poly(sp.cancel(v*den.as_expr()), s) for v in [-left, -right, forward]]
    a, d, u = coeff
    assert den.degree() == len(TABLE[name])
    scale = 10**30
    z = isqrt(int(sp.floor(ratio*scale**2)))
    root = Q(z, scale), Q(z+1, scale)
    assert root[0]**2 <= ratio < root[1]**2
    boxes = []
    target = []
    for item in TABLE[name]:
        node = item[0]
        if isinstance(node, int):
            box = shrink(den, (Q(node, 10**11), Q(node+1, 10**11)))
        else:
            box = (node, node)
            assert den.eval(-node) == 0
        assert box[0] > (0 if not boxes else boxes[-1][1])
        boxes.append(box)
        row = list(item[1:])
        if len(row) == 2:
            row.insert(1, row[0])
        target.append(row)
        lo, hi = evaluate(den.diff(), box)
        assert lo*hi > 0
        for j, (num, val) in enumerate(zip(coeff, row)):
            if val == 0:
                assert box[0] == box[1] and num.eval(-box[0]) == 0
            else:
                p = mul(evaluate(num, box), (1/hi, 1/lo))
                if j == 2:
                    p = mul(p, root)
                assert val-1 < p[0]*10**5 <= p[1]*10**5 < val+1
        if node in (gam, b):
            assert (a*d-ratio*u*u).eval(-node) >= 0
            if row[2]:
                assert (row[0]-1)*(row[1]-1) > (abs(row[2])+1)**2
    regular = den
    for pole in (gam, b):
        if regular.eval(-pole) == 0:
            regular = regular.exquo(sp.Poly(s+pole, s))
    assert (a*d-ratio*u*u).rem(regular).is_zero
    w = [q[2] for q in target]
    if name == "F":
        assert w[0]-1 > 2-w[1]-w[3] > 0
    if len(name) > 1:
        # Early negative residues can all be supplied by part of the first.
        until = -1 if name[1] == "3" else -2
        assert w[0]-1 > sum(1-z for z in w[1:until] if z < 0)
        assert w[until] < 0
        if name[1] == "4":
            assert w[-1] > 0
    return den, coeff, boxes, target


def real(q):
    return mp.mpf(int(q.p))/int(q.q)


def scalar(poly):
    c = [real(x) for x in poly.all_coeffs()]
    return lambda t: mp.polyval(c, t)


def branches(name, certificate):
    den, coeff, boxes, target = certificate
    f, df = scalar(den), scalar(den.diff())
    poles = []
    for lower, upper in boxes:
        lo, hi = real(lower), real(upper)
        poles.append(lo if lo == hi else mp.findroot(lambda z: f(-z), (lo, hi)))
        assert lo <= poles[-1] <= hi
    ratio = real(LINKS[name][2])
    a, d, u = [[scalar(p)(-z)/df(-z) for z in poles] for p in coeff]
    w = [mp.sqrt(ratio)*x for x in u]
    for j, row in enumerate(target):
        for k, vector in enumerate((a, d, w)):
            if row[k] == 0:
                vector[j] = mp.mpf(0)
    rt = [mp.sqrt(a[j]/d[j]) if w[j] else None for j in range(len(w))]
    paths = []
    residual = w.copy()
    if name == "F" or name.endswith("3"):
        for j in range(1, len(w)):
            if w[j] >= 0:
                continue
            for i in range(j):
                if residual[i] <= 0:
                    continue
                amount = min(residual[i], -residual[j])
                if amount > mp.mpf("1e-55"):
                    paths.append(([i, j], [amount, -amount]))
                    residual[i] -= amount
                    residual[j] += amount
                if abs(residual[j]) < mp.mpf("1e-55"):
                    break
    if name.endswith("4"):
        last, main = len(w)-1, len(w)-2

        def triple(i, j, v):
            # v is the mass on the left of a (+,-,+) triple.
            right = v*(poles[j]-poles[i])/(poles[last]-poles[j])
            data = [v, -v-right, right]
            paths.append(([i, j, last], data))
            for h, z in zip([i, j, last], data):
                residual[h] -= z

        for j in range(1, main):
            if w[j] < 0:
                triple(0, j, -w[j]*(poles[last]-poles[j])/(poles[last]-poles[0]))
        for i in range(main):
            if residual[i] > mp.mpf("1e-55"):
                triple(i, main, residual[i])
    if len(name) == 1:
        for j, z in enumerate(residual):
            if z > mp.mpf("1e-55"):
                paths.append(([j], [z]))
                residual[j] = mp.mpf(0)
    assert max(map(abs, residual)) < mp.mpf("1e-55")
    return poles, a, d, rt, paths


def rate_edges(name, certificate):
    poles, a, d, rt, paths = branches(name, certificate)
    k = 2
    edges = []
    weight = 1/mp.sqrt(real(LINKS[name][2]))
    for idx, data in paths:
        n = len(data)
        for i, z in zip(idx, data):
            a[i] -= abs(z)*rt[i]
            d[i] -= abs(z)/rt[i]
        if n == 1:
            t = rt[idx[0]]
            ortho = mp.eye(1)
            left, right = mp.sqrt(t*data[0]), mp.sqrt(data[0]/t)
        if n == 2:
            t, v = [rt[i] for i in idx]
            ortho = mp.matrix([[mp.sqrt(t), -mp.sqrt(v)],
                               [mp.sqrt(v), mp.sqrt(t)]])/mp.sqrt(t+v)
            left, right = mp.sqrt(data[0]*(t+v)), mp.sqrt(data[0]*(1/t+1/v))
        if n == 3:
            x0, y0, z0 = [mp.sqrt(abs(z)) for z in data]
            assert min(x0, y0, z0) > 0
            left = right = mp.sqrt(2)*y0
            ortho = mp.matrix([[x0, y0, z0], [mp.sqrt(2)*z0, 0, -mp.sqrt(2)*x0],
                               [x0, -y0, z0]])/left
        assert mp.norm(ortho*ortho.T-mp.eye(n)) < mp.mpf("1e-55")
        mat = ortho*mp.diag([poles[i] for i in idx])*ortho.T
        rhs = mp.matrix(n, 1)
        rhs[0] += left
        rhs[n-1] += weight*right
        z = mp.lu_solve(mat, rhs)
        assert min(z) > 0
        edges.append((0, k, left*z[0], left/z[0], False))
        for i in range(n-1):
            v = -mat[i, i+1]
            edges.append((k+i, k+i+1, v*z[i+1]/z[i], v*z[i]/z[i+1], False))
        edges.append((k+n-1, 1, right*weight/z[n-1], right*z[n-1]/weight, True))
        k += n

    for side, vector in enumerate((a, d)):
        for i, z in enumerate(vector):
            assert z > -mp.mpf("1e-55")
            if z > mp.mpf("1e-55"):
                edges.append((side, k, z/poles[i], poles[i], False))
                k += 1
    assert all(min(u, v) > 0 for _, _, u, v, _ in edges)
    return edges, k-2


def schur(edges, n, s0):
    """Build the raw discounted generator before any elimination."""
    q = mp.eye(n+2)*s0
    for i, j, u, v, _ in edges:
        q[i, i] += u
        q[j, j] += v
        q[i, j] -= u
        q[j, i] -= v
    return q[:2, :2]-q[:2, 2:]*(q[2:, 2:]**-1)*q[2:, :2]


def conditional(name, s0):
    br = real(b)
    lr = br+1
    a = (s0**2+2*lr*s0+lr+1)/(s0+1)
    y = (a-mp.sqrt(a*a-4*lr))/2
    if name == "F":
        return y*((s0+2*br-1)*y-br+1)/(s0+br)
    if name == "G":
        return y*((s0+1)*y+br-1)/(s0+br)
    return y**int(name[1])


def schedule(p, h):
    """Return blocks of links, marking only the very last link of each."""
    result = []
    for j in range(2*h*p):
        name = "B" if j < h*p else "A"
        if j % p:
            block = [name+"3"]*(j % p)
        elif j in (0, h*p):
            block = [("F" if j == 0 else "G"), name+"3", name+"3"]
        else:
            block = [name+"4"]*2
        result.append(block)
    return result


def numerical(certificates):
    mp.dps = 85
    graphs = {n: rate_edges(n, z) for n, z in certificates.items()}
    sizes = dict(F=10, G=6, A3=15, B3=11, A4=23, B4=18)
    assert {k: n+1 for k, (_, n) in graphs.items()} == sizes
    trials = 0
    for s0 in [mp.mpf(0), mp.mpf(".03"), mp.mpf(".7"), mp.mpf("4")]:
        matrices = {k: schur(edges, n, s0) for k, (edges, n) in graphs.items()}
        ys = {k: conditional(k, s0) for k in graphs}
        assert min(ys.values()) > 0
        for k, z in matrices.items():
            assert abs(z[1, 0]-real(LINKS[k][2])*z[0, 1]) < mp.mpf("1e-54")
        for i, j in product(graphs, repeat=2):
            if LINKS[i][1] != LINKS[j][0]:
                continue
            a, b0 = matrices[i], matrices[j]
            diagonal = a[1, 1]+b0[0, 0]-s0
            residual = diagonal*ys[j]+b0[0, 1]+a[1, 0]*ys[i]*ys[j]
            assert abs(residual) < mp.mpf("1e-54")
            trials += 1
    return trials


def exact_windows():
    assert sp.cancel(F+G-2*x**2) == 0
    assert sp.cancel(F-G-2*(b-1)*x*(x-1)/W) == 0
    assert L*L/(4*b) == Q(441, 440)
    # Keep the two deviations as formal variables attached to their slots.
    cases = records = 0
    for p in range(1, 20):
        for h in range(1, 7):
            steps = schedule(p, h)
            word = sum(steps, [])
            assert all(LINKS[a][1] == LINKS[b][0] for a, b in zip(word, word[1:]+word[:1]))
            size = dict(F=10, G=6, A3=15, B3=11, A4=23, B4=18)
            assert sum(size[i] for i in word) == 13*h*p*(p-1)+82*h-14
            assert len(set([8]+[3*i for i in range(1, p)])) == p
            m = h*p
            signs = [int(j == 0)-int(j == m) for j in range(2*m)]
            for j in range(m):
                top = [signs[(j+k) % (2*m)] for k in range(m)]
                opposite = [signs[(j+m+k) % (2*m)] for k in range(m)]
                assert sum(map(abs, top)) == 1
                assert all(x == -y for x, y in zip(top, opposite))
                records += 1
            assert sum(a*b for a, b in zip(signs, signs[m:]+signs[:m])) == -2
            cases += 1
    return cases, records


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    cert = {name: tables(name) for name in LINKS}
    total = sum(len(q) for q in TABLE.values())
    print(f"Exact identities for {len(cert)} links, {total} pole rows and {3*total} residues.")
    print(f"Checked {numerical(cert)} assembled terminal equations at 85 digits.")
    cases, records = exact_windows()
    print(f"Checked {cases} schedules, phase counts and {records} opposite window pairs.")


if __name__ == "__main__":
    main()
