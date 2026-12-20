"""Independent finite checks for Two-Grids.tex, using the standard library.

The interpolation and shared-interval identities are tested over a field.
The geodesic calculation compares integer coefficients before evaluating
any complex exponentials. None of these tests proves identifiability.
"""

from collections import Counter, deque
from math import isqrt
from random import Random

P, GEN = 85765681, 31


def grids(n):
    w = pow(GEN, (P-1)//n, P)
    assert (P-1) % n == 0
    x = [pow(w, j, P) for j in range(n)]
    z = x + [GEN*v % P for v in x]
    assert len(set(z)) == 2*n and pow(w, n, P) == 1
    return x, z


def rank(rows):
    """Rank of short rows over the finite field."""
    pivots = {}
    for row in rows:
        row = [x % P for x in row]
        for j, u in enumerate(row):
            if u == 0:
                continue
            if j not in pivots:
                inv = pow(u, -1, P)
                pivots[j] = [x*inv % P for x in row]
                break
            other = pivots[j]
            for k in range(j, len(row)):
                row[k] = (row[k]-u*other[k]) % P
    return len(pivots)


def reading_tests():
    tests = 0
    for n in range(7, 24):
        if (P-1) % n:
            continue
        x, z = grids(n)
        # Two extra columns represent starts in other, constant classes.
        y = [[(7*t*x[j]+13*pow(t*x[j], -1, P)) % P for t in z]+[17, 19]
             for j in range(n)]
        pairs = zip(y[0], y[1], y[2], y[3])
        gate = [(a*d-b*c) % P for a, b, c, d in pairs]
        assert gate[-2:] == [0, 0] and len(set(gate[:-2])) == 1 and gate[0]
        rows = [gate]
        for m in range(1, n-1):
            if m == 1:
                products = y[:3]
            else:
                products = []
                for skip in range(3):
                    row = [1]*len(gate)
                    for j in range(m+1):
                        if j != skip:
                            row = [a*b % P for a, b in zip(row, y[j])]
                    products.append(row)
            # Only differences of equally many factors are used.
            for row in products[1:]:
                rows.append([a-b for a, b in zip(row, products[0])])
            modes = [[pow(t, k, P) for t in z]+[0, 0] for k in range(-m, m+1)]
            assert rank(rows) == rank(rows+modes) == 2*m+1
            tests += 1
    return tests


def interpolation():
    """Recover all coefficients on two grids by solving per residue."""
    rng = Random(165)
    tests = singles = 0
    for n in range(7, 35):
        if (P-1) % n:
            continue
        x, z = grids(n)
        for m in range(n):
            r = n-m-1
            c = {a: rng.randrange(1, P) for a in range(-r, r+1)}
            values = [sum(v*pow(t, a, P) for a, v in c.items()) % P for t in z]
            # The kernel of the comparisons has the claimed dimension.
            rows = [[(1 if j < n else -1)*pow(t, a, P)
                     for j, t in enumerate(z)] for a in range(-m, m+1)]
            assert all(sum(a*b for a, b in zip(row, values)) % P == 0 for row in rows)
            assert 2*n-rank(rows) == len(c)
            # Independent inversion using the two ordinary Fourier transforms.
            ans = {}
            for a in range(n):
                h = [pow(t, -a, P) for t in x]
                u, v = [sum(q*w for q, w in zip(h, data))*pow(n, -1, P) % P
                        for data in (values[:n], values[n:])]
                d = [e for e in range(-r, r+1) if e % n == a]
                if len(d) == 2:
                    b, e = d
                    l, k = pow(GEN, b, P), pow(GEN, e, P)
                    ans[b] = (v-k*u)*pow(l-k, -1, P) % P
                    ans[e] = (u-ans[b]) % P
                    singles += 1
                elif d:
                    ans[d[0]] = u
                    assert u*pow(GEN, d[0], P) % P == v
                else:
                    assert u == v == 0
            assert c == ans
            tests += 1
    return tests, singles


def shared_interval():
    """Generate rectangular blocks, including rare classes with no marks."""
    rng = Random(476)
    tests = internal = failures = empty = 0
    for h in range(1, 6):
        for n in (7, 8, 11):
            p = n*h
            for trial in range(24):
                mixed = {i for i in range(p) if rng.randrange(4) != 0}
                if trial == 0 and h > 1:
                    mixed = set(range(0, p, h))
                mixed.discard(p-1)
                size = [2 if i in mixed else 1 for i in range(p)]
                matrices = [[[rng.randrange(1, P) for _ in range(size[(i+1) % p])]
                             for _ in range(size[i])] for i in range(p)]
                # Independent multiplication from prescribed initial rows.
                phi = []
                for i in range(p):
                    row = [pow(size[i], -1, P)]*size[i]
                    data = [1]
                    for ell in range(1, p+1):
                        mat = matrices[(i+ell-1) % p]
                        row = [sum(a*b for a, b in zip(row, col)) % P for col in zip(*mat)]
                        if ell % h == 0:
                            data.append(sum(row) % P)
                    phi.append(data)
                for j in range(h):
                    if all(i in mixed for i in range(j, p, h)):
                        empty += 1
                    for k in range(2, n+1):
                        bad = 0
                        for i in range(j, p, h):
                            x, y = phi[i], phi[(i+h) % p]
                            lhs = x[k]*y[k-2] % P
                            rhs = x[k-1]*y[k-1] % P
                            cuts = [l for l in range(h, (k-1)*h+1) if (i+l) % p not in mixed]
                            if cuts:
                                assert lhs == rhs
                                internal += all(l % h for l in cuts)
                            else:
                                bad += 1
                                failures += (lhs != rhs)
                            tests += 1
                        if k >= 3:
                            assert bad <= max(0, (len(mixed)+h-1)//h-k+2)
    assert min(internal, failures, empty) > 0
    return tests, internal, failures, empty



def arc_counts():
    """Remove exceptional edges, bounding separated marks on each path."""
    tests = valid = 0
    for n in range(1, 9):
        for edges in range(1 << n):
            # For each marked start, all reachable marks at distance three
            # or more along ordinary edges are forbidden.
            far = [0]*n
            for i in range(n):
                for step in range(n):
                    if edges >> ((i+step) % n) & 1:
                        break
                    if step >= 2:
                        far[i] |= 1 << ((i+step+1) % n)
            for marks in range(1 << n):
                tests += 1
                if not edges and marks:
                    continue
                if any(far[i] & marks for i in range(n) if marks >> i & 1):
                    continue
                assert marks.bit_count() <= 3*edges.bit_count()
                valid += 1
    return tests, valid


def budgets():
    counts = small = 0
    for n in range(7, 105):
        for b in range(n):
            for d in range(1, (n-b-5)//2 + 1):
                end = b+min(d+1, 4)
                assert n-d-end >= 4
                for k in range(2, end+1):
                    bad = max(0, b-k+2)
                    assert 2*n-2*bad > 2*(2*d+k)
                    counts += 1
                m = 1+d//end
                assert 2*(n-b) > 3*(4*m)
                small += end < b+4
    return counts, small


def geodesics():
    """Compare the two cyclic distance kernels as integer coefficient lists."""
    rng = Random(190)
    tests = pairs = 0
    for n in (41, 42, 43, 47, 51, 58, 71, 88):
        cyclic = [min(i, n-i) for i in range(n)]
        lap = [cyclic[i-1]+cyclic[(i+1) % n]-2*cyclic[i] for i in range(n)]
        assert lap[0] == 2 and sum(lap) == 0
        assert all(lap[i] == -(1+(n % 2 == 0)) if cyclic[i] == n//2 else lap[i] == 0
                   for i in range(1, n))
        for h in range(1, 6):
            p = n*h
            # Vertices 0,...,n-1 and a closing step 1-n. Further steps
            # have images 0,+1,-1 in the quotient modulo n.
            steps = {0, 1, p-1, (1-n) % p, n-1}
            for a in range(p):
                if a % n in (0, 1, n-1) and rng.randrange(5) < 2:
                    steps.update([a, -a % p])
            r = len(steps)
            d = {0: 0}
            q = deque([0])
            while q:
                x = q.popleft()
                for a in steps:
                    v = (x+a) % p
                    if v not in d:
                        d[v] = d[x]+1
                        q.append(v)
            assert len(d) == p and all(d[(i-j) % p] == cyclic[i-j]
                                       for i in range(n) for j in range(n))
            # Pair counts at x before multiplying by the complex phases.
            mass = Counter((j+a) % p for a in steps for j in range(n))
            assert max(mass.values()) <= 3
            assert sum(v*v for v in mass.values()) <= 3*n*r
            coeff = [0]*n
            for i in range(n):
                for j in range(n):
                    coeff[i-j] += sum(d[(i-j+a-b) % p] for a in steps for b in steps)
            assert coeff == [coeff[-i] for i in range(n)]
            assert all(abs(v-n*r*r*cyclic[i]) <= 2*n*r*r for i, v in enumerate(coeff))
            tests += 1
            pairs += (n*r)**2
    return tests, pairs


def main():
    assert all(P % k for k in range(2, isqrt(P)+1))
    print(f"Mode-reading ranks: {reading_tests()}")
    grids_count, doubles = interpolation()
    print(f"Grid inversions: {grids_count}, two coefficients at one residue: {doubles}")
    overlap, extra, failures, empty = shared_interval()
    print(f"Shared intervals: {overlap}, interior marks only: {extra}, failed identities"
          f" without a mark: {failures}, classes without marks: {empty}")
    counts, valid = arc_counts()
    print(f"Marked circles: {counts}, satisfying arc restrictions: {valid}")
    counts, small = budgets()
    print(f"Interpolation bounds: {counts}, shorter probe lists: {small}")
    cycles, pairs = geodesics()
    print(f"Shortest cycles: {cycles}, smoothed distance pairs: {pairs}")


if __name__ == "__main__":
    main()
