"""Exact finite checks for Periodic-Markers.tex. Use the standard library only."""
from fractions import Fraction
from itertools import combinations, permutations, product


def slots():
    """Check all products of two marker entries by the allocations on pp. 4–5."""
    count = 0
    for g in range(1, 22):
        for ratio in range(3, 8):
            M = ratio * g // 2
            for j in range(1, M + 1):
                # For a common placement with every residue free, (6) gives all
                # products. At lag g, residue zero must instead be eliminated.
                if j != g:
                    start = j-g if j < g and j+g > M else 0
                    free = {k % g for k in range(start, start + M + 1) if k not in (0, j)}
                    assert len(free) == g
                else:
                    for t in range(1, g):
                        start = 0 if 2*t <= g else t-g
                        free = [k % g for k in range(start, start + M + 1) if k not in (0, j)]
                        assert free.count(t) >= 2
                        assert len(set(free) | {0}) == g
                count += g*g
    return count


def extend_basis(basis, row):
    """Integer row operations. Entries index the possible rotations."""
    row = tuple(row)
    for pivot, vector in sorted(basis.items()):
        if row[pivot]:
            row = tuple(vector[pivot]*x - row[pivot]*y for x, y in zip(row, vector))
    if any(row):
        pivot = next(k for k, x in enumerate(row) if x)
        basis[pivot] = row


def rotation_tests():
    count = 0
    for H in range(2, 10):
        for word in product(range(3), repeat=H):
            if not all(word < word[j:] + word[:j] for j in range(1, H)):
                continue
            for h in range(1, H):
                if H % h:
                    continue
                d = H // h
                # Once the class modulo h is known, concatenate blocks of h.
                # It suffices to test strict rank growth for the d rotations.
                basis = {0: (1,) * d}
                for block in range(d - 1):
                    old = tuple(basis.values())
                    if len(old) == d:
                        break
                    for offset in range(h):
                        tests = [word[((i + block)*h + offset) % H] for i in range(d)]
                        for v in old:
                            extend_basis(basis, (a*b for a, b in zip(v, tests)))
                    assert len(basis) > len(old)
                assert len(basis) == d
                assert h - 1 + (d - 1) * h == H - 1
                count += 1
    return count


def midpoint_tests():
    count = 0
    for k in range(2, 7):
        for labels in product((-1, 0, 1), repeat=k):
            l, u = min(labels), max(labels)
            for c, d in product((-1, 0, 1), repeat=2):
                if not all(-1 <= x + gap <= 1 for x in labels for gap in (c, d)):
                    continue
                mean = Fraction(-c - d, 2)
                if (l < mean < u) or (l == mean == u):
                    assert l + u == 2 * mean
                    count += 1
    return count


def root_tests():
    count = 0
    for den in range(2, 14):
        for j in range(den):
            kappa = Fraction(j, den)
            C = 1 - kappa**2
            for i in range(-4 * den, 4 * den + 1):
                x = Fraction(i, den)
                if x in (-1, 0, 1):
                    continue
                a, b, c = x*(x-1)/2, 1-x*x, x*(x+1)*C/2
                disc = b*b - 4*a*c
                assert disc == (1-x*x)*(1-kappa**2*x*x)
                for z, value in ((1-kappa, 1+kappa*x), (1+kappa, 1-kappa*x)):
                    assert a*z + b + c/z == value
                if abs(x) < 1:
                    assert a*c < 0
                elif disc >= 0 and 1+kappa*x > 0:
                    assert a > 0 and b < 0 and c > 0 and kappa*x >= 1
                count += 1
    return count


def six_steps():
    """Exhaust the root orders for six letters after the three initial steps."""
    count = 0
    for b0, b1, c0, c1 in product((1, 2, 3), repeat=4):
        if max(b0, b1) != 2 or min(c0, c1) > 2:
            continue
        # The min at the third level is 1. B already has mass at least 1/4.
        third_increase = Fraction(max(2, c0, c1) - 1, 2)
        if 4 * third_increase > max(c0, c1):
            continue
        assert third_increase == Fraction(1, 2)
        # Equality in the bound for both pairs with strictly positive masses.
        if min(b0, b1, c0, c1) < 2:
            continue
        assert (b0, b1, c0, c1) == (2, 2, 2, 2)
        # The two roots must separate opposite signs in the cyclic order.
        for order in permutations(range(6)):
            def separates(a, b, l, r):
                i, j = sorted((order.index(a), order.index(b)))
                a_side = [i < order.index(x) < j for x in l]
                b_side = [i < order.index(x) < j for x in r]
                return (all(a_side) and not any(b_side)) or (
                    all(b_side) and not any(a_side))
            assert not (separates(2, 3, (0, 1), (4, 5)) and
                        separates(4, 5, (0, 1), (2, 3)))
            count += 1
    assert count == 720
    return count


def variance():
    count = 0
    for g in range(1, 31):
        for n in range(g + 1, 4*g+2):
            for i, j in combinations(range(g + 1), 2):
                # Difference of block mean squares, multiplied by g.
                assert n*(j-i) > g
                count += 1
    return count


if __name__ == "__main__":
    print("Periodic markers")
    for name, test in (("two-marker tests", slots), ("rotation selectors", rotation_tests),
                       ("midpoint tests", midpoint_tests), ("norm quadratics", root_tests),
                       ("six-letter orders", six_steps), ("variance gaps", variance)):
        print(f"  {test():>10,} {name}")
