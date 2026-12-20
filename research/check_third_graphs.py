"""Independent finite checks for Third-Graphs.tex, standard library only.

The calculations in the finite field test rational identities and rank.
They do not model the positivity of rates or the spectral argument.
"""

from itertools import combinations, product
from math import comb, gcd, isqrt, prod

P = 85765681
GEN = 31


def inv(a):
    return pow(a, -1, P)


def psi(z):
    return z * inv((1-z)**2) % P


def derivative(z):
    return z * (1+z) * inv((1-z)**3) % P


def powers(n):
    assert (P-1) % n == 0
    root = pow(GEN, (P-1)//n, P)
    z = [pow(root, j, P) for j in range(n)]
    assert len(set(z)) == n and pow(root, n, P) == 1
    return z


def connected(n, steps, banned):
    available = ((1 << n)-1) ^ sum(1 << j for j in banned)
    seen = available & -available
    while True:
        reach = seen
        for j in steps:
            reach |= (seen << j) | (seen >> (n-j))
        reach &= available
        if reach == seen:
            return reach == available
        seen = reach


def cayley_cuts():
    """All symmetric generating sets of degree at least four, without
    involutions. By translation, test maximal deletions containing zero."""
    groups = cuts = 0
    for n in range(5, 16):
        for k in range(2, (n-1)//2+1):
            for half in combinations(range(1, (n+1)//2), k):
                if gcd(n, *half) != 1:
                    continue
                steps = half+tuple(n-v for v in half)
                for rest in combinations(range(1, n), k-1):
                    assert connected(n, steps, (0, *rest))
                    cuts += 1
                groups += 1
    return groups, cuts


def cross(u, v):
    return sum(x*y for x, y in zip(u, v)) % P


def discrepancy(y):
    n = len(y)
    return [sum(y[i]**2 * (y[(i+j) % n]-y[i-j]) for i in range(n)) * inv(n) % P
            for j in range(n)]


def rows(y, j, k):
    n = len(y)
    for x in (y, [y[-i] for i in range(n)]):
        for i in range(n):
            yield x[i], x[(i+j) % n], x[(i+k) % n]


def affine(rows3, values):
    """Interpolation in 1, X, Y, Z, followed by evaluation on every row."""
    basis = {}
    for (x, y, z), value in zip(rows3, values):
        row = [1, x, y, z, value % P]
        for k, u in basis.items():
            row = [(a-row[k]*b) % P for a, b in zip(row, u)]
        if not any(row[:4]):
            assert row[-1] == 0
            continue
        k = next(i for i in range(4) if row[i])
        r = inv(row[k])
        u = [a*r % P for a in row]
        for i, v in list(basis.items()):
            basis[i] = [(a-v[k]*b) % P for a, b in zip(v, u)]
        basis[k] = u
        if len(basis) == 4:
            break
    coefs = [basis[i][-1] for i in range(4)]
    assert all(cross((1, *row), coefs) == val % P for row, val in zip(rows3, values))
    return coefs


def triangles(y, b, curve, rules):
    """Construct (11) and (12) by cancelling overlaps with edge products.
    Check the simultaneous equations on both lists and eliminate Z."""
    n = len(y)
    count = recover = 0
    for j, k in combinations(range(1, n), 2):
        if not b[j]*b[k]*b[k-j]:
            continue
        data = list(rows(y, j, k))
        u, v, w = inv(b[j]), inv(b[k-j]), inv(b[-k])
        f = [-(u*x*y1+v*y1*z+w*z*x) for x, y1, z in data]
        a, d, e, h = affine(data, f)
        terms = [x*y1*z % P for x, y1, z in data]
        overlaps = [(cross(terms[:n], col[:n])-cross(terms[n:], col[n:]))*inv(n) % P
                    for col in zip(*data)]
        assert sum(overlaps) % P == 0
        m = overlaps[1]*u % P
        q = overlaps[2]*inv(b[k]) % P
        f = [-(t+m*x*y1+q*x*z) for t, (x, y1, z) in zip(terms, data)]
        a1, d1, e1, h1 = affine(data, f)
        rules[(j, k)] = [((), -a1), ((0,), -d1), ((j,), -e1), ((k,), -h1),
                         ((0, j), -m), ((0, k), -q)]
        lost = 0
        for x, y1, z in data:
            r0 = u*x*y1+a+d*x+e*y1
            r1 = v*y1+w*x+h
            t0 = m*x*y1+a1+d1*x+e1*y1
            t1 = x*y1+q*x+h1
            assert (r0*t1-r1*t0) % P == 0
            if r1 % P:
                assert -r0*inv(r1) % P == z
                recover += 1
            else:
                lost += 1
        if curve:
            # On the explicit rational curve the linear denominator
            # has degree at most four in the parameter.
            assert lost <= 4
        count += 1
    return count, recover



def subset_means(y, z=None):
    """Check all translated subsets up to reversal on the smaller lists.
    For the rational family also compute c_J from the principal part."""
    n = len(y)
    ip = inv(n)
    if z is not None:
        xt = [psi(GEN*r % P) for r in z]
        fixed = [None]+[psi(r) for r in z[1:]]
        common = psi(pow(GEN, n, P))
    for mask in range(1 << (n-1)):
        slots = [0]+[k+1 for k in range(n-1) if mask >> k & 1]
        a = sum(prod(y[(i+j) % n] for j in slots) for i in range(n))
        b = sum(prod(y[(i-j) % n] for j in slots) for i in range(n))
        assert (a-b) % P == 0
        if z is not None:
            value = sum(prod(xt[(i+j) % n] for j in slots) for i in range(n))*ip
            factor = n*sum(prod(fixed[j-i] for j in slots if j != i) for i in slots)
            assert (value-factor*common) % P == 0
    return 1 << (n-1)


def all_orders(y, b, rules):
    """Reconstruct every product of degree six and up using only lower
    degrees, then compare with a direct cyclic sum in the first list."""
    n = len(y)
    for j in range(1, n):
        if b[j]:
            continue
        data = list(rows(y, j, 1 if j != 1 else 2))
        a, c, d, e = affine(data, [x*v for x, v, _ in data])
        assert not e
        rules[(j,)] = [((), a), ((0,), c), ((j,), d)]
    moments = {}
    pairs = triples = 0
    for size in range(n+1):
        for slots in combinations(range(n), size):
            direct = sum(prod(y[(i+j) % n] for j in slots) for i in range(n)) % P
            if size <= 5:
                moments[slots] = direct
                continue
            chosen = next(((i, j) for i, j in combinations(slots, 2) if not b[j-i]), None)
            if chosen is None:
                chosen = slots[:3]
                triples += 1
            else:
                pairs += 1
            base = chosen[0]
            key = tuple(v-base for v in chosen[1:])
            untouched = set(slots)-set(chosen)
            value = 0
            for part, factor in rules[key]:
                reduced = tuple(sorted(untouched | {base+v for v in part}))
                assert len(reduced) < size
                value += factor * moments[reduced]
            moments[slots] = value % P
            assert moments[slots] == direct
    return pairs, triples


def curve_trials():
    moments = pairs = count = recovered = binary = cubic = 0
    for n in [*range(5, 14), 18, 24, 35]:
        z = powers(n)
        t = GEN
        assert pow(t, 2*n, P) != 1
        y = [(2-psi(t*r % P)) % P for r in z]
        assert len(set(y)) == n
        reflected = [(2-psi(inv(t)*r % P)) % P for r in z]
        assert reflected == [y[-i] for i in range(n)]
        if n <= 13:
            moments += subset_means(y, z)
        b = discrepancy(y)
        assert all(sum(y[i]*z[i*a % n] for i in range(n)) % P for a in range(n))
        for g in range(1, n):
            assert b[g] == n*n * derivative(z[g]) * derivative(pow(t, n, P)) % P
            if g*2 == n:
                assert b[g] == 0
                continue
            assert b[g] != 0
            r = z[g]
            ri = inv(r)
            for start, labels in ((t, y), (inv(t), reflected)):
                for i in range(n):
                    u = 2+inv(2-labels[i])
                    v = 2+inv(2-labels[(i+g) % n])
                    assert ((v-ri*u)*(r*u-v)-(r-ri)**2) % P == 0
                    assert (v-ri*u)*inv(r-ri) % P == start*z[i] % P
                    pairs += 1
        rules = {}
        a, c = triangles(y, b, True, rules)
        if n <= 13:
            f, g = all_orders(y, b, rules)
            binary += f
            cubic += g
        count += a
        recovered += c
    return moments, pairs, count, recovered, binary, cubic


def sparse_trials():
    """A second family has 3 nonconstant entries in arithmetic progression.
    Reversal agrees on all distinct-slot products. Here the exceptional
    constant of (10) is present and the discrepancy graph is sparse."""
    moments = count = recover = binary = 0
    for n in range(7, 14):
        y = [6, 8, 12]+[5]*(n-3)
        moments += subset_means(y)
        b = discrepancy(y)
        edges = {j for j in range(n) if b[j]}
        support = {0, 1, 2}
        assert edges == {1, 2, n-1, n-2}
        assert edges | {0} == {(i-j) % n for i in support for j in support}
        for j in range(1, n):
            vanish = all((y[i]-5)*(y[i-j]-5) == 0 for i in range(n))
            assert vanish == (j not in edges)
        rules = {}
        a, c = triangles(y, b, False, rules)
        f, g = all_orders(y, b, rules)
        assert g == 0
        binary += f
        count += a
        recover += c
    return moments, count, recover, binary


def four_row_counts():
    """The monochromatic triples and determinant used in Sections 9-11."""
    sizes = []
    for labels in product(range(2), repeat=7):
        sizes.append(sum(labels[i] == labels[j] == labels[k]
                         for i, j, k in combinations(range(7), 3)))
    assert min(sizes) == 5 and max(sizes) == comb(7, 3)
    assert comb(7, 3)*2**4 == 560
    assert 35+7*comb(6, 2)*3 == 350
    patterns = 0
    for a, b, i, u, v, w in product(range(4), repeat=6):
        if a in (v, w) or b in (i, u):
            continue
        # Translate the last row to the origin and expand there.
        matrix = [(x-a, y-b, (x-a)*(y-b)) for x, y in ((v, u), (w, b), (a, i))]
        (x1, y1, z1), (x2, y2, z2), (x3, y3, z3) = matrix
        det = x1*(y2*z3-y3*z2)+y1*(z2*x3-z3*x2)+z1*(x2*y3-x3*y2)
        assert det == (w-a)*(i-b)*(u-b)*(v-a) != 0
        patterns += 1
    return len(sizes), patterns


def window_counts():
    cases = 0
    for n in range(5, 101):
        best = n
        for j, k in combinations(range(2, n), 2):
            gap = max(j-2, k-j-1, n-k-1)
            best = min(best, gap)
            cases += 1
        assert best == (n-4+2)//3
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active.")
    assert all(P % k for k in range(2, isqrt(P)+1))
    groups, cuts = cayley_cuts()
    print(f"Cyclic graphs: {groups} generating sets, {cuts} deletions")
    a, b, c, d, f, g = curve_trials()
    print(f"Rational example: {a} subsets, {b} pairs, {c} triangles, {d} recoveries")
    a, c, d, f1 = sparse_trials()
    print(f"Sparse example: {a} subsets, {c} triangles, {d} recoveries")
    print(f"Higher products: {f+f1} pair reductions, {g} triangle reductions")
    colors, patterns = four_row_counts()
    print(f"Four rows: {colors} partitions, {patterns} nonzero determinants")
    print(f"Probe windows: {window_counts()} placements")


if __name__ == "__main__":
    main()
