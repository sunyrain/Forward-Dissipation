"""Finite checks for the five-law half-window draft. Standard library, Python 3.9+.

The context test uses an incidence matrix, independently of the proof by paths
and cycles. The root test enumerates admissible first jumps and continuations.
The calculations do not certify network realizability or the infinite theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import argparse


def primitive_necklaces(q, n):
    """Lexicographically first rotation, with all n rotations distinct."""
    a = [0] * (n + 1)

    def gen(i, period):
        if i > n:
            if period == n:
                yield tuple(a[1:])
            return
        lo = a[i - period]
        a[i] = lo
        yield from gen(i + 1, period)
        for c in range(lo + 1, q):
            a[i] = c
            yield from gen(i + 1, i)

    yield from gen(1, 1)


def contexts(word, n):
    twice = word * 2
    ctx = defaultdict(list)
    for i in range(len(word)):
        ctx[twice[i:i+n]].append(i)
    return ctx


def check_rank(p, n, ctx):
    """Full rank mod 2 certifies full rational rank, hence full real rank."""
    rows = {}
    for starts in sorted(ctx.values(), key=len):
        mask = sum(1 << i for i in starts)
        for _ in range(n):
            v = mask
            while v:
                j = v.bit_length() - 1
                if j not in rows:
                    rows[j] = v
                    break
                v ^= rows[j]
            if len(rows) == p:
                return
            mask = ((mask << 1) & ((1 << p) - 1)) | (mask >> (p - 1))
    raise AssertionError(("rank not established over F2", p, n, ctx))


def kernel_coordinates(rows, width):
    """Rows are integer constraints. Return the restrictions of all coordinate
    functionals to a rational basis of the nullspace, by exact elimination."""
    pivots = {}
    for row in rows:
        v = {i: Q(v) for i, v in row.items() if v}
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = {i: x / v[j] for i, x in v.items() if i != j}
                break
            scale = v.pop(j)
            for i, x in pivots[j].items():
                v[i] = v.get(i, 0) - scale*x
                if not v[i]:
                    del v[i]
    free = [i for i in range(width) if i not in pivots]
    cols = [None] * width
    for j in reversed(range(width)):
        if j in pivots:
            cols[j] = tuple(-sum(w*cols[i][k] for i, w in pivots[j].items())
                            for k in range(len(free)))
        else:
            cols[j] = tuple(int(j == i) for i in free)
    for row in rows:
        assert all(sum(v*cols[i][k] for i, v in row.items()) == 0 for k in range(len(free)))
    return cols


def compare_contexts(p, n, left, right):
    """No assumption that the projected lists agree up to rotation.
    For every matching context, equality of slot sums implies equality of the
    multisets of restricted evaluation functionals at each slot."""
    constraints = []
    for w, starts in left.items():
        for j in range(n):
            row = {(i + j) % p: 1 for i in starts}
            row.update({p + (i + j) % p: -1 for i in right[w]})
            constraints.append(row)
    cols = kernel_coordinates(constraints, 2*p)
    for row in constraints:
        assert Counter(cols[i] for i in row if row[i] == 1) == Counter(
            cols[i] for i in row if row[i] == -1)
    assert Counter(cols[:p]) == Counter(cols[p:])


def audit_necklaces(q, bound):
    total = pairs = not_covered = 0
    for p in range(1, bound + 1):
        n = p//2 + 1
        known = defaultdict(list)
        count = 0
        for w in primitive_necklaces(q, p):
            count += 1
            ctx = contexts(w, n)
            check_rank(p, n, ctx)
            covered = {(s[0] + j) % p for s in ctx.values() if len(s) == 1 for j in range(n)}
            not_covered += int(len(covered) < p)
            key = tuple(sorted((b, len(s)) for b, s in ctx.items()))
            for prev in known[key]:
                compare_contexts(p, n, contexts(prev, n), ctx)
                pairs += 1
            known[key].append(w)
        total += count
        # Every rooted word comes from one primitive necklace at a divisor.
        if p == 1:
            counts = {}
        counts[p] = count
        assert sum(k*c for k, c in counts.items() if p % k == 0) == q**p
    print(f"PASS colors={q}, periods 1..{bound}: {total} primitive necklaces, "
          f"{pairs} nonrotational pairs with equal window counts, "
          f"{not_covered} necklaces with sites outside all singleton windows.")


def check_guide():
    """Reproduce the two projected necklaces shown on page 3."""
    a, b = "000101001", "000100101"
    windows = "00010 00100 00101 01000 01001 01010 10001 10010 10100".split()
    assert b not in a * 2
    first, second = contexts(a, 5), contexts(b, 5)
    assert sorted(first) == sorted(second) == windows
    assert all(len(starts) == 1 for ctx in [first, second] for starts in ctx.values())
    compare_contexts(9, 5, first, second)
    print("PASS the two nonrotational 9-letter words in the guide.")


def root_events(counts, delta):
    """All balanced two-root transitions of count range at most two.
    The other two labels must have the sign pattern of (x-x_i)(x-x_j)."""
    for i, j in combinations(range(4), 2):
        if len({(counts[k] + int(i < k < j)) % 2
                for k in range(4) if k not in (i, j)}) != 1:
            continue
        for a, b in product(range(1, 5), repeat=2):
            if delta[i]*a + delta[j]*b:
                continue
            w = list(counts)
            w[i] += a
            w[j] += b
            if max(w) - min(w) <= 2:
                yield i, j, a, b, tuple(x - min(w) for x in w)


def check_root_paths(bound):
    """Visit every state possible before a first unequal jump, with bounded
    integer weights. The order argument in the paper has no bound on weights."""
    tests = steps = surviving = 0
    for a, b, d in product(range(1, bound + 1), repeat=3):
        c = b + d - a
        if not (b > a and c > d and c <= bound and gcd(a, b, c, d) == 1):
            continue
        delta = (a, -b, c, -d)
        tests += 1
        new = {(0,)*4}
        seen = set()
        while new:
            state = new.pop()
            seen.add(state)
            assert state[0] == state[3] and state[1] == state[2]
            for i, j, u, v, nxt in root_events(state, delta):
                if u == v:
                    if nxt not in seen:
                        new.add(nxt)
                    continue
                steps += 1
                assert state == (0,)*4
                assert sorted((u, v)) == [1, 2]
                for *_, end in root_events(nxt, delta):
                    surviving += 1
                    assert delta == (1, -2, 2, -1)
                    assert (nxt, end) in (((2, 1, 0, 0), (2, 2, 1, 0)),
                                          ((0, 0, 1, 2), (0, 1, 2, 2)))
    assert surviving == 2
    print(f"PASS {tests} primitive signed weight patterns (magnitudes <= {bound}), "
          f"{steps} first unequal jumps, {surviving} continuations up to the next level.")


def check_windows():
    first = (1, 0, -1, -1)
    second = (1, 1, 0, -1)
    legal = set()
    trials = 0
    for i, j, a, b in product(range(4), range(4), range(-1, 2), range(-1, 2)):
        trials += 1
        # A common gap that can touch every extreme, followed by two-end tests.
        if any(abs(z+t) > 1 for z, ys in [(a, first), (b, second)] for t in ys):
            continue
        assert a == b == 0
        if all(abs(t[i]+t[j]) <= 1 for t in [first, second]):
            legal.add((i, j))
    assert legal == {(i, j) for i, j in product(range(4), repeat=2) if (i < 2) != (j < 2)}
    print(f"PASS {trials} endpoint and cut-sum configurations, "
          f"{len(legal)} ordered pairs across the split.")


def check_abstract_obstruction():
    """Abstract cyclic lists beyond the network setting: lower moments and
    every observable slot product agree. A longer window distinguishes them."""
    a = (-2, 1, 1)
    b = (-1, -1, 2)
    value = {-2: (1, -2, 0), -1: (1, -1, 0), 1: (1, 1, 0),
             2: (1, 2, 0), None: (0, 0, 1)}

    def log_product(row):
        ans = 1
        for x in row:
            ans *= (5+x) if x is not None else 3
        return ans

    def law(row, n):
        out = Counter()
        for i in range(len(row)):
            w = (row*2)[i:i+n]
            nonblank = [j for j, x in enumerate(w) if x is not None]
            for size in range(len(nonblank)+1):
                for chosen in combinations(nonblank, size):
                    amount = 1
                    for j in chosen:
                        amount *= value[w[j]][1]
                    out[tuple(nonblank), chosen] += amount
        return out

    for h in range(1, 33):
        lists = [tuple(t for x in word for t in (x,) + (None,)*(h-1)) for word in (a,b)]
        one, two = lists
        assert law(one, 3*h//2+1) == law(two, 3*h//2+1)
        assert law(one, 2*h+1) != law(two, 2*h+1)
        assert 28*log_product(one) == 27*log_product(two)
        for deg in (0, 1, 2):
            assert sum(x**deg for x in a) == sum(x**deg for x in b)
    print("PASS 32 abstract five-or-fewer-letter examples. No physical network is asserted.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    audit_necklaces(2, 12 if args.quick else 19)
    audit_necklaces(3, 8 if args.quick else 11)
    check_guide()
    check_root_paths(10 if args.quick else 40)
    check_windows()
    check_abstract_obstruction()
