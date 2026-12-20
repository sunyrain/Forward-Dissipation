"""Exact checks for Two-Omissions.tex, using only standard Python."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random


def cover_bound():
    """Check all four refinements, including the affine tails for k >= 54."""
    comparisons = 0
    for t, steps, at40 in [(1, 9, 30), (2, 18, 22), (3, 22, 17), (4, 9, 29)]:
        assert t-1+steps <= 24
        for k in range(40, 54):
            count = 4*k+4-(t-1)*(k-t+3)
            for _ in range(steps):
                count = count*(6*t-1)//(6*t)
            if k == 40:
                assert count == at40
            assert count < k-t+3-steps
            comparisons += 1
        ratio = Fraction(6*t-1, 6*t)**steps
        k = 54
        assert ratio*(4*k+4-(t-1)*(k-t+3)) < k-t+3-steps
        assert (5-t)*ratio < 1
        comparisons += 2
    for size in range(5, 25):
        assert size*(40-size+3) > 4*40+4 and size > 4
    for width in [3, 4]:
        assert width*(40-width+2) > 2*40+2 and width > 2
    return comparisons


def det(rows):
    """Tiny integer determinants for the deletion of a column."""
    return sum(prod(row[i] for row, i in zip(rows, p))*(-1)**sum(
        j > k for h, j in enumerate(p) for k in p[h+1:])
        for p in permutations(range(len(rows))))


def cofactors():
    rng = Random(3990)
    nonsingular = 0
    for t in range(2, 5):
        for _ in range(30):
            rows = []
            for _ in range(t-1):
                q = [rng.randrange(-7, 8) for _ in range(t-1)]
                rows.append(q+[-sum(q)])
            minors = [(-1)**j*det([row[:j]+row[j+1:] for row in rows])
                      for j in range(t)]
            assert len(set(minors)) == 1
            nonsingular += minors[0] != 0
            orders = [rng.randrange(-25, 26) for _ in range(t)]
            assert sum(orders)-min(orders) == max(
                sum(orders[:j]+orders[j+1:]) for j in range(t))
    return nonsingular


def polynomial(xs):
    coeff = [1]
    for x in xs:
        coeff = [a-x*b for a, b in zip([0]+coeff, coeff+[0])]
    return tuple(coeff)


def weighted(xs, weights):
    m = len(xs)
    poles = [polynomial(xs[:j]+xs[j+1:]) for j in range(m)]
    return tuple(tuple(sum(weights[(i+l) % m]*poles[i][k] for i in range(m))
                       for k in range(m)) for l in range(m))


def correlations(weights):
    m = len(weights)
    return tuple(sum(x*weights[(i+l) % m] for i, x in enumerate(weights)) for l in range(m))


def interpolation():
    """Repeated roots, non-repeated roots and arbitrary cyclic order."""
    data = [((-1, -1, 2), (-2, 1, 1)),
            ((-7, -1, 1, 7), (-5, -5, 5, 5)),
            ((-10, -9, -1, 1, 9, 10), (-11, -6, -5, 5, 6, 11)),
            ((-13, -11, -2, 2, 11, 13), (-14, -7, -7, 7, 7, 14))]
    rng = Random(207)
    vectors = successes = 0
    for x, y in data:
        m = len(x)
        a, b = polynomial(x), polynomial(y)
        assert a[0] != b[0] and a[1:] == b[1:]
        derivative = tuple(j*v for j, v in enumerate(a) if j)
        for _ in range(7):
            x, y = tuple(rng.sample(x, m)), tuple(rng.sample(y, m))
            candidates = [dict(), dict()]
            for side, points in enumerate((x, y)):
                for v in product((-1, 0, 1), repeat=m):
                    rows = weighted(points, v)
                    assert tuple(map(sum, zip(*rows))) == tuple(sum(v)*d for d in derivative)
                    signature = (rows[1:], correlations(v), sum(v))
                    candidates[side].setdefault(signature, []).append(v)
                    vectors += 1
            for key in candidates[0].keys() & candidates[1].keys():
                for left, right in product(candidates[0][key], candidates[1][key]):
                    assert len(set(left+right)) == 1
                    successes += 1
    return vectors, successes


def rotate(word, j):
    return word[j:]+word[:j]


def anchored():
    """Exact support masks and the uniform weight on all matching shifts."""
    cases = 0
    for n in range(3, 15):
        for mask in range(1, (1 << n)-1):
            if (mask | (mask >> 1) | ((mask & 1) << (n-1))) == (1 << n)-1:
                continue
            labels = tuple((-1)**i*(i+1) if mask >> i & 1 else 0 for i in range(n))
            active = tuple(i for i, x in enumerate(labels) if x)
            target = prod(labels[i] for i in active)
            values = [prod(labels[(i+j) % n] for i in active) for j in range(n)]
            assert set(values) == {0, target}
            h = next(i for i in range(1, n+1) if values[i % n])
            assert n % h == 0 and h >= 3
            assert [i for i, z in enumerate(values) if z] == list(range(0, n, h))
            cases += 1
    return cases


def cross_locations():
    cases = 0
    for p in range(11, 141):
        possible = {}
        for d in range(1, p):
            mandatory = {d-1, d+1} & set(range(2, p-1))
            assert mandatory
            for center in [set(), {d} & set(range(2, p-1))]:
                key = tuple(sorted(mandatory | center))
                if key in possible:
                    assert possible[key] == d
                possible[key] = d
                for h in mandatory:
                    pairs = [(x, y) for x in (0, 1) for y in (d, (d+1) % p)
                             if (y-x) % p == h]
                    assert len(pairs) == 1
                    x, y = pairs[0]
                    assert len({x, x+1, y, (y+1) % p}) == 4
                cases += 1
    return cases


def exceptional():
    """Enumerate the last binary cases using signed and repeated exceptions."""
    cases = [0]*3
    for p in range(11, 27):
        for c in (1, 2):
            if p % 2 and c == 2:
                continue
            for pos in combinations(range(1, p), c-1):
                special = [0, *pos]
                # Each interval between exceptions is forced by its first color.
                for colors in product((0, 1), repeat=c):
                    for anomalies in product((-3, 2, 4), repeat=c):
                        a = []
                        for j, (i, end) in enumerate(zip(special, special[1:]+[p])):
                            a += [anomalies[j]]+[(colors[j]+t) % 2 for t in range(end-i-1)]
                        if min(a.count(0), a.count(1)) < (p-1)//2:
                            continue
                        tests = [[x*y for x, y in zip(z, rotate(z, 1))]
                                 for z in (a, [1-v for v in a])]
                        indices = [tuple(i for i, v in enumerate(t) if v) for t in tests]
                        assert all(len(ix) == p-2*a.count(j) for j, ix in enumerate(indices))
                        if c == 1:
                            if p % 2:
                                assert list(map(len, indices)) == [1, 1]
                            else:
                                j = int(len(indices[0]) == 0)
                                assert indices[j] == (0, p-1)
                                assert tests[j][0] == tests[j][-1] != 0
                            cases[0] += 1
                            continue
                        if any(1 < v-u < p-1 for u, v in indices):
                            cases[1] += 1
                            continue
                        starts = [u if v-u == 1 else v for u, v in indices]
                        d = (starts[1]-starts[0]) % p
                        assert d
                        for j in range(2, p-1):
                            coef = sum(x*y for x, y in zip(tests[0], rotate(tests[1], j)))
                            if j in (d-1, d+1):
                                assert coef
                            if abs(d-j) > 1:
                                assert coef == 0
                        cases[2] += 1
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(f"Checked {cover_bound()} degree comparisons and {cofactors()} nonzero cofactor systems.")
    count, solutions = interpolation()
    print(f"Checked {count} interpolation vectors. All {solutions} matched pairs are constant.")
    print(f"Checked {anchored()} support sets, {cross_locations()} relative positions")
    print(f"and {sum(exceptional())} cyclic lists with one or two exceptional slots.")


if __name__ == "__main__":
    main()
