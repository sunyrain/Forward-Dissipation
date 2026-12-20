"""Finite checks for Affine-Line.tex, using only exact arithmetic.

Enumerate two binary pairs of labels at periods through ten. The support
test works on arbitrary signed arrays, and the quotient-dimension test
uses Vandermonde forms over a prime field. No network is inferred from
the synthetic words or the finite-field calculation.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, prod


def require(check, detail):
    if not check:
        raise ArithmeticError(detail)


def rotate(z, j):
    return z[j:] + z[:j]


def words(n):
    """Even and odd positions each use a binary alphabet, modulo even shifts."""
    for z in product((0, 1), repeat=2*n):
        if any(rotate(z, 2*j) < z for j in range(1, n)):
            continue
        u, w = z[::2], z[1::2]
        yield (z, Fraction(sum(u), n), Fraction(sum(w), n),
               Fraction(sum(w[i]*(u[i]+u[(i+1) % n]) for i in range(n)), n))


def integer_word(z, a, k):
    # Enough to clear both denominators. The first pair was normalized to 0,1.
    d = a.denominator * k.denominator
    return [int(d*(a+k*t)) if i % 2 else d*t for i, t in enumerate(z)]


def moment(x, offsets):
    return sum(x[i] * prod(x[(i+j) % len(x)] for j in offsets)
               for i in range(len(x)))


def four_values():
    pool = {m: list(words(m)) for m in range(1, 6)}
    valid = pairs = 0
    for m in pool:
        for n in range(1, m+1):
            for z, u, v, c in pool[m]:
                for z1, u1, v1, c1 in pool[n]:
                    # Given the mean, a frequency difference must be nonzero
                    # on both pairs. The mean then fixes k and lag one fixes a.
                    if u == u1 or v == v1:
                        continue
                    k = (u1-u)/(v-v1)
                    if k <= 0:
                        continue
                    a = -k*(c-c1)/(2*(u-u1))
                    if a in (0, 1) or a+k in (0, 1):
                        continue
                    valid += 1
                    x, y = integer_word(z, a, k), integer_word(z1, a, k)

                    def equal(*offsets):
                        return n*moment(x, offsets) == m*moment(y, offsets)

                    require(equal() and equal(1), (z, z1, a, k))
                    if any(not equal(j) for j in range(2, m+1)):
                        continue
                    pairs += 1
                    require(m == n, (m, n, x, y))
                    # Just the antipodal triples suffice at equal periods.
                    require(any(not equal(i, m) for i in range(1, m)), (x, y))
    print(f"Four labels. {valid} exact candidates, {pairs} matched all lags, "
          "none matched the antipodal triples.")


def three_values():
    # Every integral order word whose cyclic sums lie in [-1,1] is a
    # difference of neighboring binary partial sums after choosing an origin.
    pool = {}
    for n in range(1, 12):
        reps = set()
        for u in product((0, 1), repeat=n):
            z = tuple(u[i]-u[i-1] for i in range(n))
            reps.add(min(rotate(z, i) for i in range(n)))
        pool[n] = [[Fraction(moment(z, (h,)), n) for h in range(6)] for z in reps]
    tests = 0
    for n in pool:
        for t in range(1, n+1):
            seen = {}
            for row in pool[t]+pool[n]:
                key = tuple(row[1:n//2+1])
                require(row[0] == seen.setdefault(key, row[0]), (t, n, key, row))
                tests += 1
    print(f"Three labels. {tests} correlation rows with determined variance.")


def transform(x, matrices):
    if not matrices:
        return x
    a, b, c, d = matrices[0]
    y = transform(x[:len(x)//2], matrices[1:])
    z = transform(x[len(x)//2:], matrices[1:])
    return ([a*u+b*v for u, v in zip(y, z)] +
            [c*u+d*v for u, v in zip(y, z)])


def support():
    matrices = ((1, 1, 1, -1), (1, 2, -2, 1), (-1, 1, 2, 3))
    count = 0
    for k in range(1, 4):
        for seq in ((matrices[0],)*k, matrices[:k]):
            for x in product((-1, 0, 1), repeat=2**k):
                if any(x):
                    y = transform(x, seq)
                    require(sum(map(bool, x))*sum(map(bool, y)) >= 2**k, (x, y))
                    count += 1
    print(f"Tensor support bound. {count} signed arrays and matrix sequences.")


def rank(rows, p):
    pivots = {}
    for row in rows:
        for j, z in enumerate(row):
            if not z:
                continue
            if j not in pivots:
                inv = pow(z, -1, p)
                pivots[j] = [v*inv % p for v in row[j:]]
                break
            for k, value in enumerate(pivots[j], j):
                row[k] = (row[k] - z*value) % p
    return len(pivots)


def homogeneous(d, n, p):
    # Distinct evaluation nodes in the prime field. Each choice between
    # the left and right forms is a square Vandermonde basis.
    indices = range(d)
    cols = {m: i for i, m in enumerate(combinations_with_replacement(indices, n))}
    rows = []
    if n >= 2:
        for base in combinations_with_replacement(indices, n-2):
            for j in range(d):
                row = [0] * len(cols)
                for a, b in product(indices, repeat=2):
                    k = cols[tuple(sorted((*base, a, b)))]
                    row[k] = (row[k] + (2*j+1)**a * (2*j+2)**b) % p
                rows.append(row)
    return len(cols) - rank(rows, p)


def quotient():
    for d in range(1, 6):
        dims = [homogeneous(d, n, 1009) for n in range(d+2)]
        require(dims == [comb(d, n) for n in range(d+2)], (d, dims))
        require(sum(dims) == 2**d, (d, dims))
    print("Homogeneous quotient. 25 dimensions in one to five variables modulo 1009.")


if __name__ == "__main__":
    four_values()
    three_values()
    support()
    quotient()
