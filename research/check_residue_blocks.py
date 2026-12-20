"""Independent finite checks for Residue-Blocks.tex. Exact arithmetic throughout."""
from fractions import Fraction
from itertools import combinations, product
from math import ceil, gcd, prod
from random import Random

import sympy as sp


def reset():
    """Check both tensor families from positive block matrices with unequal rows."""
    tests = 0
    rng = Random(123125)

    def probability(n):
        vals = sp.Matrix(1, n, [rng.randrange(1, 9) for _ in range(n)])
        return vals/sum(vals)

    for period in range(1, 7):
        widths = [1+(i*i+i+period) % 3 for i in range(period)]
        n = sum(widths)
        rows, lifts = sp.zeros(period, n), sp.zeros(n, period)
        cols, mat, obs = sp.zeros(n, period), sp.zeros(n), sp.zeros(n)
        for i, size in enumerate(widths):
            j = (i+1) % period
            a, b = sum(widths[:i]), sum(widths[:j])
            rows[i, a:a+size] = probability(size)
            for h in range(size):
                lifts[a+h, i] = 1
                cols[a+h, i] = sp.Rational(rng.randrange(1, 11), 5)
                obs[a+h, b:b+widths[j]] = probability(widths[j])/rng.randrange(2, 9)
        shift = sp.Matrix(period, period, lambda i, j: int((i+1) % period == j))
        mat = lifts*shift*rows
        # Perturb two rows where possible while keeping the row constraint.
        for i, size in enumerate(widths):
            j = (i+1) % period
            a, b = sum(widths[:i]), sum(widths[:j])
            if min(size, widths[j]) >= 2:
                for h, k in product(range(2), repeat=2):
                    mat[a+h, b+k] += (-1)**(h+k)*rows[i, a+1-h]/100
        assert min(mat) >= 0
        assert rows*mat == shift*rows
        delta = cols*shift*rows
        hat = mat+delta
        d = sp.ones(period, 1)+rows*cols*sp.ones(period, 1)
        assert rows*hat == sp.diag(*d)*shift*rows
        assert prod(d) > 1
        a = rows*obs*cols*sp.ones(period, 1)
        f = rows*obs*sp.ones(n, 1)
        assert rows*obs*delta == sp.diag(*a)*(shift**2)*rows
        assert rows*mat**2 == shift**2*rows
        initial = sp.ones(1, period)*rows/period
        for length in range(2, 5):
            for bits in product((0, 1), repeat=length):
                for mark, last in product((0, 1), repeat=2):
                    state = initial*hat if mark else initial
                    for h, bit in enumerate(bits):
                        if last and h == length-1:
                            state *= obs if bit else mat
                        else:
                            state *= obs*delta if bit else mat**2
                    got = sum(state)
                    want = sum((d[i-1] if mark else 1)*prod(
                        (f if last and z == length-1 else a)[(i+2*z) % period]
                        for z, bit in enumerate(bits) if bit) for i in range(period))/sp.Integer(period)
                    assert got == want
                    tests += 1
    return tests


def components(columns):
    """A basis index connects to every vector using it in its expansion."""
    mat = sp.Matrix.hstack(*columns)
    basis = mat.rref()[1]
    reduced = mat[:, list(basis)]
    left = (reduced.T*reduced).inv()*reduced.T
    expansion = left*mat
    parts = [{i} for i in range(mat.cols)]
    for h, i in enumerate(basis):
        join = {j for j in range(mat.cols) if expansion[h, j]}
        assert i in join
        merge = set().union(*(p for p in parts if p & join))
        parts = [p for p in parts if not p & join]+[merge]
    assert sum(mat[:, sorted(p)].rank() for p in parts) == mat.rank()
    return parts


def split(families):
    columns = [sp.kronecker_product(*f) for f in families]
    parts = components(columns)
    for part in parts:
        ranks = [sp.Matrix.hstack(*(families[i][j] for i in part)).rank()
                 for j in range(len(families[0]))]
        assert sp.Matrix.hstack(*(columns[i] for i in part)).rank() >= 1+sum(r-1 for r in ranks)
    return parts, sp.Matrix.hstack(*columns)


def tight():
    """Three normalized competing products can attain the component bound."""
    a, b = sp.eye(2).columnspace()
    c = (a+b)/2
    rows = [(a, a, a), (b, b, b),
            (a, 2*a-c, a), (a, b, c), (2*b-c, b, b)]
    parts, mat = split(rows)
    coeff = sp.Matrix([3, 3, -2, -2, -2])
    assert parts == [set(range(5))] and mat.rank() == 4
    assert mat*coeff == sp.zeros(8, 1)
    assert all(sum(x) == 1 for f in rows for x in f)
    assert (mat*sp.diag(*coeff)).nullspace() == [sp.ones(5, 1)]


def samples():
    rng = Random(123125)
    x, y = sp.eye(2).columnspace()
    factors = (x, y, x-y, x+y)
    count = 0
    for m in range(2, 5):
        for _ in range(18):
            size = rng.randrange(4, 15)
            data = [tuple(rng.choice(factors) for _ in range(m)) for _ in range(size)]
            parts, _ = split(data)
            count += len(parts)
    return count


def bounds():
    checked = exact = 0
    for p in range(1, 101):
        max_length = 0
        for r in range(p, 401):
            g = gcd(p, r)
            k, h = r//p, r//(2*p)
            if r == p:
                length = 4
            elif p == g:
                length = h*p+1
                if k % 2:
                    length = max(length, 4*k+2)
            else:
                z = 2+Fraction(r-p, p-g)
                assert z <= 2*k+1
                length = 2*ceil(z)-1+int(z.denominator == 1)
                if k == 1:
                    assert (length == 6) == (r == 2*p-g)
                for a in range(p//g, p+1, p//g):
                    b = (r*a)//p
                    assert b*p == a*r
                    assert a+b <= 2+ceil(z)*(a-1)
                    if a+b == 2+ceil(z)*(a-1):
                        assert a == p//g and z.denominator == 1
            max_length = max(length, max_length)
            assert max_length <= max(4*k+2, h*p+1)
            if h and p >= 13:
                assert max_length == h*p+1
                exact += 1
            checked += 1
    return checked, exact


def overlap():
    cases = 0
    for b in range(2, 7):
        m = 2*b+1
        mask = (1 << (m-1))-1
        bad = [sum(1 << i for i in p) for p in combinations(range(m), b-1)]
        for i, j in product(bad, repeat=2):
            assert ((i >> 1) | j) & mask != mask
            cases += 1
    for p in range(1, 24):
        for b in range(3, 20, 2):
            r = p*b
            step = p//2 if p % 2 == 0 else (p+r)//2
            assert (step*2) % r == p
            values = [2+(i*i+i+17) % 7 for i in range(r)]
            means = [Fraction(sum(values[j::p]), b) for j in range(p)]
            corr = [Fraction(sum(x*values[(i+h*p) % r] for i, x in enumerate(values)), r)
                    for h in range(b)]
            assert sum(corr)/b == sum(x*x for x in means)/p
            assert corr[1:] == corr[:0:-1]
            assert corr[0]-sum(corr)/b == sum((x-means[i % p])**2
                                               for i, x in enumerate(values))/r
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(f"Checked {reset()} weighted and unweighted tensors from block matrices.")
    tight()
    print(f"Checked the tight three-factor example and {samples()} connected parts.")
    count, exact = bounds()
    print(f"Checked {count} period bounds, including {exact} in the sharp regime.")
    print(f"Checked {overlap()} overlapping pairs and 207 cyclic averages.")


if __name__ == "__main__":
    main()
