"""Finite tests for Active-Class.tex, using the standard library.

Integer moments are unnormalized. The rank test is over a finite field
and uses its own matrices, independently of the Lean proof.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod


def mom(x, offsets):
    return sum(prod(x[(i + j) % len(x)] for j in offsets)
               for i in range(len(x)))


def test_pair(x, y, counts):
    p = len(x)
    b = [mom(x, (0, 0, j)) - mom(y, (0, 0, j)) for j in range(p)]
    assert all(t == -b[-j] for j, t in enumerate(b))
    support = [j for j, t in enumerate(b) if t]
    if not support:
        counts["vanishing"] += 1
        return
    h = gcd(p, *support)
    if len(support) == 2:
        assert sorted(x) == sorted(y)
        counts["reflection"] += 1
    else:
        def center(w):
            ids = [j for j in range(h) if len(set(w[j::h])) > 1]
            assert len(ids) == 1
            i, = ids
            u = w[i:] + w[:i]
            return tuple(sum(u[j::h]) for j in range(h))
        assert center(x) == center(y)
        counts["localization"] += 1
        counts["proper subgroup"] += int(h > 1)
    if h > 1:
        # Put the first mixed pair at 0,j. By the hypothesis it suffices
        # to test a second pair which overlaps it (exchange ends as needed).
        for j in range(1, p):
            if j % h == 0:
                continue
            for k in range(1, p):
                if k % h:
                    assert mom(x, (0, j, 0, k)) == mom(y, (0, j, 0, k))
                    counts["overlap"] += 1


def short_words():
    counts = Counter()
    for p in range(3, 9):
        def minimal(w):
            return min(w[t:]+w[:t] for t in range(p))
        masks = [tuple(j for j, s in enumerate(w) if s)
                 for w in product((0, 1), repeat=p)
                 if 1 <= sum(w) <= 4 and w == minimal(w)]
        seen = defaultdict(list)
        for x in product(range(1, 5), repeat=p):
            if x == minimal(x):
                seen[tuple(mom(x, I) for I in masks)].append(x)
                counts["orbits"] += 1
        for bucket in seen.values():
            for x, y in combinations(bucket, 2):
                test_pair(x, y, counts)
    # Reverse a five-letter cycle inside a larger period. Reversal preserves
    # every squarefree cyclic moment for length 5, by reflection of the sets.
    for h in range(2, 6):
        for u in [(1, 2, 4, 5, 7), (1, 3, 3, 2, 6)]:
            def lift(v):
                return tuple(t if not s else 2*s for t in v for s in range(h))
            x, y = lift(u), lift(u[::-1])
            for r in range(1, 5):
                for J in combinations(range(1, len(x)), r-1):
                    assert mom(x, (0, *J)) == mom(y, (0, *J))
            test_pair(x, y, counts)
    assert min(counts[k] for k in ["reflection", "localization",
                                   "proper subgroup", "overlap"]) > 0
    return counts


P = 85765681


def rank(rows):
    basis = {}
    for row in rows:
        v = [x % P for x in row]
        for i, z in basis.items():
            if v[i]:
                c = v[i]
                v = [(a-c*b) % P for a, b in zip(v, z)]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            c = pow(v[i], -1, P)
            basis[i] = [x*c % P for x in v]
    return len(basis)


def differences():
    runs = 0
    for m in range(5, 22):
        if (P-1) % m:
            continue
        root = pow(31, (P-1)//m, P)
        assert len({pow(root, i, P) for i in range(m)}) == m
        for a, b in combinations(range(1, (m+1)//2), 2):
            if gcd(m, a, b) != 1:
                continue
            for c in range(1, m):
                # Assemble both difference equations (10) on every slot
                # and verify that the only freedom is the common constant.
                rows = []
                for i, t in enumerate((a, b)):
                    z = pow(root, c*t, P)
                    for j in range(m):
                        row = [0]*(m+2)
                        row[j], row[(j+t) % m] = m, -m
                        row[m+i] = (1-z) - m*(int(j == 0) - z*int(j+t == m))
                        rows.append(row)
                assert rank(rows) == m+1
                runs += 1
    return runs


def probe():
    # A single spike in each otherwise constant active word. Put opposite
    # changes at two starts, one pointing to the active spike and another
    # pointing to a constant class. This forces nonzero nuisance terms.
    runs = 0
    for m, h in product((6, 8, 9), range(2, 6)):
        p = m*h
        x = [9 if j == 0 else 3+j % h if j % h > 1 else 3 for j in range(p)]
        for s, k in product(range(1, h), (1, 2)):
            v = h-s
            q = [0]*p
            q[-v], q[1-v] = 1, -1
            for size in range(4):
                diffs = set()
                for T in combinations(range(k, m), size):
                    offsets = [v+t*h for t in T]
                    assert all(k*h < j < p for j in offsets)
                    left = [q[i]*prod(x[(i+j) % p] for j in offsets)
                            for i in range(p)]
                    assert sum(left) == 0
                    diffs.add(sum(left[s::h]))
                    runs += 1
                assert diffs == {3**size}
    return runs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print("Active class:", dict(short_words()))
    print("Two-direction ranks:", differences())
    print("Conditional insertions with nonzero offsets:", probe())
