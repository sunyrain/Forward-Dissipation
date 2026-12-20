"""Exact examples and finite checks for Shorter-Windows.tex."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import sympy as sp


def deletion_components(q):
    """Each vacant slot permits a cyclic cut and arbitrary reinsertion."""
    masks = range(1, 2**q - 1)
    roots = list(range(2**q))

    def root(i):
        while roots[i] != i:
            roots[i] = roots[roots[i]]
            i = roots[i]
        return i

    first = {}
    mask_low = (1 << (q-1))-1
    canonical = [min(((k << j) & mask_low) | (k >> (q-1-j))
                     for j in range(q-1)) for k in range(1 << (q-1))]
    for mask in masks:
        for i in range(q):
            if mask >> i & 1:
                continue
            cut = (mask >> (i+1)) + ((mask % (1 << i)) << (q-1-i))
            roots[root(mask)] = root(first.setdefault(canonical[cut], mask))
    bins = defaultdict(set)
    for mask in masks:
        bins[mask.bit_count()].add(root(mask))
    assert len(bins) == q-1 and all(len(b) == 1 for b in bins.values())
    assert len({root(m) for m in masks}) == q-1
    return len(masks)


def centered_word(q, t):
    """Cyclic filter (t-z)/(1-tz) applied to the centered one-spike word."""
    # Work modulo z**q-1, scaling the result to mean zero and lag -1.
    base = [F(t**j, 1-t**q) for j in range(q)]
    a = [t*x - base[i-1] for i, x in enumerate(base)]
    h = [q*x-sum(a) for x in a]
    assert sum(h) == 0
    return h


def inner(a, b, m):
    q = len(a)
    return sum(x*b[(i+m) % q] for i, x in enumerate(a))/q


def check_shift(q, t):
    r = q-1
    h, k = centered_word(q, t), centered_word(r, t)
    w = [h[(i+1) % q] - h[i] for i in range(q)]
    for m in range(1, r):
        # eta = (0,1), n = (qr,-qr) on the centered two-dimensional space.
        assert inner(k, k, m) == inner(h, h, m) == -1
        assert inner(h, w, m) == 0
        assert inner(w, h, m) == (q if m == 1 else 0)
        assert inner(w, w, m) == (-q if m == 1 else 0)
    assert inner(h, h, 0) == q-1 and inner(k, k, 0) == r-1
    assert inner(w, w, 0) == 2*q


def check_windows(q):
    """All tensor entries of an algebraic example with one correction.

    It checks why the tensor comparison alone allows (6). These formal
    vectors carry no assumption of realization by physical rates.
    """
    r = q-1
    b = (1, -1, 0)
    f = [(1, -1, q), (1, q-1, -q)] + [b]*(q-2)
    g = [b, (1, r-1, 0)] + [b]*(r-2)
    eta, n = (0, 0, 1), (0, q*r, -q*r)

    def tensor(word, tests, start):
        return prod(word[(start+j) % len(word)][z] for j, z in enumerate(tests))

    for tests in product(range(3), repeat=r):
        lhs = sum(tensor(f, tests, i) for i in range(q))
        rhs = sum(tensor(g, tests, j) for j in range(r))
        rhs += sum(eta[tests[i]]*n[tests[i+1]]*prod(
            b[z] for j, z in enumerate(tests) if j not in (i, i+1))
                   for i in range(r-1))
        assert r*lhs == q*rhs
    return 3**r


def symbolic():
    q, b, c, e, y, s, a, d = sp.symbols("q b c e y s a d")
    r = q-1
    u = b+r*(c+e-2*b)/q
    observed = ((q-2)*c*e+b*(c+e))/q
    correction = sp.solve(sp.Eq(b*u + (r-1)*y/r, observed), y)[0]
    assert sp.cancel(b*u+correction-(r*c*e+b**2)/q) == 0
    assert sp.expand(sum(x**3 for x in (a+b, -a+c, a-b, -a-c))
                     - 6*a*(b**2-c**2)) == 0
    quartic = sp.prod(s-z for z in (a, b, c, -a-b-c))
    assert sp.expand(quartic).coeff(s, 1) == sp.expand((a+b)*(a+c)*(b+c))
    assert sp.diff(a+a*a-3*a*a*(a+1)/(a+2), a).subs(a, 1) == -sp.Rational(4, 3)
    norm = (1+r*a)*(1+r*d)
    assert sp.expand(norm-1-r*(a+d)-r**2*a*d) == 0


def quarters(x, y):
    return [(x, y), (-y, x), (-x, -y), (y, -x)]


def chord(a, b, p):
    return (a[0]-p[0])*(b[1]-p[1])-(a[1]-p[1])*(b[0]-p[0])


def square_signs(t):
    """A trigonometric quadratic with four prescribed zero directions."""
    first = quarters(F(1), F(0))
    second = quarters((1-t*t)/(1+t*t), 2*t/(1+t*t))
    points = first+second
    checks = adjacent = 0
    for a, b in product(combinations(range(4), 2), repeat=2):
        poles = set(a) | {4+i for i in b}
        u, v, w, z = [p for j, p in enumerate(points) if j not in poles]
        values = [chord(u, v, p)*chord(w, z, p) for p in points]
        assert all(bool(x) == (n in poles) for n, x in enumerate(values))
        assert sum(values[:4]) == sum(values[4:])
        is_near = [j-i != 2 for i, j in (a, b)]
        signs = [values[k+i]*values[k+j] < 0 for k, (i, j) in zip((0, 4), (a, b))]
        if any(is_near):
            if all(not x or y for x, y in zip(is_near, signs)):
                assert all(signs)
                adjacent += 1
        else:
            assert all(values[k] == values[k+2] for k in (0, 1, 4, 5))
        checks += 1
    return checks, adjacent


def check_orders():
    count = 0
    for m in (1, 2):
        for orders in product(range(-m, 3), repeat=4):
            if orders.count(-m) < 2 or sum(orders):
                continue
            target = (-2, -2, 2, 2) if m == 2 else (-1, -1, 1, 1)
            assert tuple(sorted(orders)) == target or (
                m == 1 and tuple(sorted(orders)) == (-1, -1, 0, 2))
            count += 1
    return count


def ring(q, seed):
    """Design positive rates from a rational physical passage root at s=1."""
    f = [sp.Rational(seed+i, 3*seed+i+1) for i in range(q)]
    v = [sp.Rational(i+1, seed+q) for i in range(q)]
    u = [(1+v[i-1]*(1-f[i-1]))/(1/f[i]-1) for i in range(q)]
    assert all(x > 0 for x in u+v) and prod(u) > prod(v)
    a = sp.zeros(q)
    for i in range(q):
        a[i, i] = 1+u[i]+v[i-1]
        a[i, (i+1) % q] = -u[i]
        a[i, (i-1) % q] = -v[i-1]
    cof = [a.cofactor(i, i) for i in range(q)]
    other = [u[i]*cof[i]/(v[i]*cof[(i+1) % q]*f[i]) for i in range(q)]
    assert prod(f)*prod(other) == prod(u)/prod(v)
    for root in (f, other):
        assert all((a[i, i]-v[i-1]*root[i-1])*root[i] == u[i] for i in range(q))
        form = a.copy()
        for i in range(q):
            form[i, (i+1) % q] /= root[i]
            form[i, (i-1) % q] *= root[i-1]
        assert form*sp.ones(q, 1) == sp.zeros(q, 1)


def main():
    symbolic()
    bags = sum(deletion_components(q) for q in range(4, 15))
    shifts = [(q, t) for q in range(4, 23) for t in (0, 2, 3, 4)]
    for q, t in shifts:
        check_shift(q, t)
    entries = sum(check_windows(q) for q in range(4, 10))
    residues = [square_signs(F(t, 33)) for t in range(1, 33)]
    systems = list(product(range(4, 10), range(2, 6)))
    for q, i in systems:
        ring(q, i)
    print(f"Deletion classes checked on {bags} nonempty proper subsets.")
    print(f"Verified {len(shifts)} cyclic shift examples and {entries} tensor entries.")
    print(f"Checked {check_orders()} order profiles, {sum(n for n, _ in residues)} "
          f"square residues and {sum(k for _, k in residues)} adjacent sign patterns.")
    print(f"Both branches satisfy {len(systems)} exact passage systems.")


if __name__ == "__main__":
    main()
