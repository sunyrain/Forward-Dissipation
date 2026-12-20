"""Exact finite checks for Uniform-Omissions.tex. Standard library only."""
from itertools import combinations, product
from math import prod
from random import Random


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def derivatives():
    """One mixed pair has an arbitrary joint test and prescribed marginals."""
    cases = 0
    rng = Random(89034)
    for p in (7, 8, 29, 80, 81, 82):
        for _ in range(4):
            a = [rng.randint(-7, 7) for _ in range(p)]
            joint = rng.randint(-50, 50)
            full = [joint, a[0]+a[1], 1]
            for x in a[2:]:
                full = multiply(full, [x, 1])
            windows = [0]*p
            for cut in range(p):
                indices = [(cut+j) % p for j in range(1, p)]
                value = [1]
                for i in indices:
                    if i == 0 and cut != 1:
                        value = multiply(value, [joint, a[0]+a[1], 1])
                    elif i != 1 or cut == 0:
                        value = multiply(value, [a[i], 1])
                assert len(value) == p
                windows = [x+y for x, y in zip(windows, value)]
            assert windows == [k*x for k, x in enumerate(full) if k]
            cases += p
    return cases


def slopes():
    """All partial products inside an exceptional interval can be unrelated.

    Empty intersections use the multiplicative identity. Scalar products
    outside cancel by periodicity. Test with integer cross multiplication.
    """
    rng = Random(12021)
    count = 0
    for p in range(79, 86):
        for base in ([2], [2, 3]):
            a = len(base)
            if p % a:
                continue
            for d in range(1, 24):
                weights = {(i, j): rng.randrange(1, 99)
                           for i in range(d) for j in range(i+1, d+1)}
                total = weights[0, d]*prod(base[k % a] for k in range(d, p))
                B = prod(base)
                values = []
                for n in [30, 30+a]:
                    z = 0
                    for start in range(p):
                        ids = [(start+i) % p for i in range(n)]
                        hit = [i for i in ids if i < d]
                        x = prod(base[i % a] for i in ids if i >= d)
                        if hit:
                            assert hit == list(range(hit[0], hit[-1]+1))
                            x *= weights[hit[0], hit[-1]+1]
                        z += x
                    values.append(z)
                left = (values[1]-B*values[0])*B**((p-30-a)//a)
                assert left == a*(total-B**(p//a))
                count += 1
    return count


def gaps(p, points):
    return [(b-a) % p or p for a, b in zip(points, points[1:]+points[:1])]


def separated():
    """The extreme cases j=n-1 fit even when three gaps must be odd."""
    cases = triples = 0
    for p in range(13, 124):
        n = p//2
        active = set(range(0, 2*n, 2))
        for j in range(3, n):
            odd = 2 + p % 2
            lengths = [3]*odd + [2]*(j-odd)
            lengths[-1] += 2*(n-1-j)
            assert len(lengths) == j and min(lengths) >= 2 and sum(lengths) == p
            assert sum(g % 2 for g in lengths) == odd
            points = [sum(lengths[:k]) for k in range(j)]
            assert not any(all((x+i) % p in active for x in points) for i in range(p))
            cases += 1
    for p in [13, 14, 17, 62, 81, 82, 119]:
        for j in range(6, p-5):
            for l in range(1, p):
                if l == j:
                    continue
                points = sorted([0, j, l])
                steps = gaps(p, points)
                starts = [(x-max(0, 3-g)) % p for x, g in zip(points, steps)]
                assert min(gaps(p, starts)) >= 3
                assert all((x-y) % p <= 2 for x, y in zip(points, starts))
                triples += 1
    return cases, triples


def redistributions():
    """Graph of all moves of two vacancies on small, ordered circles."""
    count = 0
    for p in range(9, 18):
        for n in range(2, min(6, (p-1)//2+1)):
            words = {}
            for rest in combinations(range(1, p), n-1):
                word = tuple(gaps(p, (0,)+rest))
                words.setdefault(tuple(x % 2 for x in word), set()).add(word)
            for group in words.values():
                stack = [next(iter(group))]
                seen = set(stack)
                while stack:
                    w = stack.pop()
                    for j, x in enumerate(w):
                        if x < 3:
                            continue
                        for k in range(n):
                            v = list(w)
                            v[j] -= 2
                            v[k] += 2
                            tup = tuple(v)
                            assert tup in group
                            if tup not in seen:
                                seen.add(tup)
                                stack.append(tup)
                assert seen == group
                count += len(group)
    return count


def word(p):
    """Integer centered shifts with constant nonzero-lag correlations.

    Multiply (2z-1)/(2-z) by 2**p-1 at the pth roots of unity.
    """
    g = [2**(p-1-j) for j in range(p)]
    h = [p*(2*g[j-1]-g[j])-sum(g) for j in range(p)]
    assert sum(h) == 0 and len(set(h)) == p
    c = [sum(x*h[(i+j) % p] for i, x in enumerate(h)) for j in range(p)]
    assert len(set(c[1:])) == 1 and c[0] == -(p-1)*c[1]
    return h


def cleared(lags, u, a):
    """Represent z²(1+z) sum C_j z^j at nontrivial pth roots."""
    p = len(lags)
    r = [lags[j % p]-u-(-1)**(j % p)*a for j in range(-2, 3)]
    result = multiply(r, [1, 1])
    result[2] += 2*a
    residue = [0]*p
    for j, x in enumerate(lags):
        residue[(j+2) % p] += x
        residue[(j+3) % p] += x
    for j, x in enumerate(result):
        residue[j] -= x
    assert len(set(residue)) == 1
    return result


def rank_tests():
    """Compute both the genuine rank-one minor and a forbidden perturbation."""
    count = 0
    rng = Random(89331)
    for p in (13, 17, 29, 41, 81, 83, 101):
        h = word(p)
        for _ in range(4):
            rows = [[rng.randrange(-7, 8) for j in range(3)] for k in range(2)]
            x = [[sum(a*h[(i+j) % p] for j, a in enumerate(row)) for i in range(p)]
                 for row in rows]
            for delta in (0, 1):
                entries = []
                for k, l in product(range(2), repeat=2):
                    values = [sum(b*x[l][(i+j) % p] for i, b in enumerate(x[k]))
                              for j in range(p)]
                    u = values[3]
                    a = delta*(l-k)
                    for j in range(3, p-2):
                        assert values[j] == u
                        values[j] += (-1)**j*a
                    entries.append(cleared(values, u, a))
                a, b, c, d = entries
                minor = [s-t for s, t in zip(multiply(a, d), multiply(b, c))]
                assert len(minor)-1 == 10 < p-1
                assert sum((-1)**j*y for j, y in enumerate(minor)) == 4*delta**2
                assert bool(any(minor)) == bool(delta)
                count += 1
    return count


def sparse_moves():
    """One or two antipodes in each parity class, up to rotation."""
    count = 0
    for p in range(82, 115, 2):
        m = p//2
        choices = [(0,), (0, m)] if m % 2 == 0 else [(0,)]
        supports = set()
        for left in choices:
            if len(left) > 1:
                supports.add(left)
            for j in range(1, p, 2):
                for right in choices:
                    supports.add(tuple(sorted(left+tuple((j+i) % p for i in right))))
        for points in sorted(supports):
            lengths = gaps(p, points)
            A = max(lengths)
            h = lengths.index(A)
            k = 2 if A-lengths[h-1] != 2 else 4
            moved = list(points)
            moved[h] = (moved[h]+k) % p
            assert sorted(lengths) != sorted(gaps(p, moved))
            D = {(x-y) % p for x in points for y in points}
            forbidden = {(x+y) % p for x in set(points).union(moved) for y in D}
            assert len(forbidden) <= 14
            candidates = {(moved[h]+i) % p for i in range(1, A-k)}
            assert len(candidates) >= 16
            l = min(candidates-forbidden)
            assert all((l-x) % p not in D for x in set(points).union(moved))
            z = {x: (-1)**i*(i+1) for i, x in enumerate(points)}
            x = [7+2*(-1)**i+z.get(i, 0) for i in range(p)]
            for test in (points, moved):
                pair = sum(prod(z.get((i+j) % p, 0) for j in test) for i in range(p))
                assert bool(pair) == (test == points)
                t = [prod(x[(i+j) % p] for j in test) for i in range(p)]
                lhs = sum(v*x[(i+l) % p] for i, v in enumerate(t))
                rhs = sum((7+2*(-1)**(i+l))*v for i, v in enumerate(t))
                rhs += sum(w*prod(7+2*(-1)**(i-l+j) for j in test)
                           for i, w in z.items())
                assert lhs == rhs
            count += 1
    return count


def marker_lists():
    """Formal one-change comparison for full shorter windows, both parities."""
    count = 0
    rng = Random(911)
    for p in (7, 8, 9, 10, 11, 12, 81, 82, 85, 86):
        r = p-2
        for baseline in ([1], [3, 8]):
            a = len(baseline)
            if p % a:
                continue
            values = []
            if p < 13:
                tests = [tuple(i for i in range(r) if mask >> i & 1)
                         for mask in range(1 << r)]
            else:
                tests = [rng.sample(range(r), rng.randint(0, r)) for _ in range(41)]
                tests.append(range(r))
            for n in (p, r):
                x = [baseline[i % a] for i in range(n)]
                x[0] += n
                starts = [i for i in range(n)
                          if all(x[(i+j) % n] != x[0]-n for j in range(2*a-1))]
                assert starts == ([0] if a == 1 else [n-1])
                values.append([sum(prod(x[(i+j) % n] for j in subset)
                                   for i in range(n)) for subset in tests])
            for v, w in zip(*values):
                assert v*r == w*p
                count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(f"Checked {derivatives()} cuts through cycles and {slopes()} normalized slopes.")
    cases, triples = separated()
    print(f"Checked {cases} isolated sets with odd gaps and {triples} triple placements.")
    print(f"Checked {redistributions()} vacancy configurations and {rank_tests()} rank tests.")
    print(f"Checked {sparse_moves()} sparse supports and {marker_lists()} marker products.")


if __name__ == "__main__":
    main()
