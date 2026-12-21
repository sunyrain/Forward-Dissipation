"""Check the graph bound at distance two and compressed ternary comparisons."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd

from graphs import MEMBERS, SIZE, transpose


def closed(g):
    for i in range(5):
        reach = 1 << i
        for _ in range(4):
            for j in MEMBERS[reach]:
                reach |= g[j]
        if any(g[j] & reach and not (reach >> j) & 1 for j in range(5)):
            return False
    return True


def run():
    # No three points collinear. At lag two each edge lies on a closed walk.
    limit = 6

    def passes(g):
        for i in range(5):
            for j in range(i):
                other = 0
                for k in range(5):
                    if k != i and k != j:
                        other |= g[k]
                if (
                    min(3, SIZE[g[i]]) + min(3, SIZE[g[j]]) + min(3, SIZE[other])
                    > limit
                ):
                    return False
        return True

    def gen(w):
        if len(w) == 5:
            gt = transpose(w)
            if all(gt) and passes(gt) and closed(w):
                yield w
            return
        for t in range(1, 32, 1 if w else 2):
            v = w + (t,)
            if len(v) < 3 or passes(v + (0,) * (5 - len(v))):
                yield from gen(v)

    def single(w):
        for i, j, k in combinations(range(5), 3):
            for mask in range(32):
                if (
                    SIZE[mask] == 3
                    and SIZE[mask & w[i]] + SIZE[mask & w[j]] + SIZE[mask & w[k]] == 1
                ):
                    return True
        return False

    ctr = Counter()
    for w in gen(()):
        if single(w):
            ctr["singleton"] += 1
        elif not any(t & 30 for t in w[1:]):
            ctr["star"] += 1
        else:
            ctr["other"] += 1
    if ctr != Counter(singleton=464, star=1):
        raise ArithmeticError(ctr)
    print("Closed graphs at distance two", dict(ctr))


@lru_cache(maxsize=2)
def profiles(n, m):
    groups = {}
    # Choose a shared letter as 0. Each circle uses at least two letters.
    # A primitive word has one strictly smallest rotation.
    for w in product(range(3), repeat=n):
        if w[0] or any(w >= w[i:] + w[:i] for i in range(1, n)):
            continue
        row = []
        for j in range(1, m + 1):
            counts = [0] * 3
            for a, b in zip(w, w[j:] + w[:j]):
                if a and b:
                    counts[a + b - 2] += 1
            row.append(tuple(counts))
        groups.setdefault((w.count(1), w.count(2)), []).append(row)
    return groups


def check_lines(p, r):
    left, right = profiles(p, p // 2), profiles(r, p // 2)
    total = 0
    for (i, j), U in left.items():
        for (h, k), V in right.items():
            a, b = r * j - p * k, p * h - r * i
            if not a or not b or a == b:
                continue
            scale = gcd(a, b)
            a //= scale
            b //= scale

            # All lag averages, including lag zero by summation, lie in (1/g) Z.
            diff = r * (a * a * i + b * b * j) - p * (a * a * h + b * b * k)
            if diff % (p * r // gcd(p, r)):
                continue

            def lag(row, t, a=a, b=b):
                return tuple(t * (x * a * a + y * a * b + z * b * b) for x, y, z in row)

            data = Counter(lag(row, p) for row in V)
            count = sum(data[lag(row, r)] for row in U)
            if count and r * (a * a * i + b * b * j) - p * (a * a * h + b * b * k) <= 0:
                raise ArithmeticError("Nonpositive variance", p, r, i, j, h, k)
            total += count
    return total


def check_windows():
    cases = 0
    for h in range(2, 501):
        offsets = (
            list(range(1, 2 * h, 2))
            if h % 2
            else list(range(1, h, 2)) + list(range(h + 2, 2 * h + 1, 2))
        )
        if (
            len({a % h for a in offsets}) != h
            or len({b for a in offsets for b in (a, a + 1)}) != 2 * h
        ):
            raise ArithmeticError(h)
        if max(offsets) > 2 * h or min(offsets) < 1:
            raise ArithmeticError(h)
        for P in (3, 4):
            m = P * h // 2
            b = (P - 1) * h - m - 1
            if b < 1:
                continue
            for width in range(1, 2 * b + 1):
                if m - width + 1 < h - 1 - (width - 1) // 2:
                    raise ArithmeticError(h, P, width)
                cases += 1
    print("Marker placements checked through h=500, rank inequalities sampled", cases)


if __name__ == "__main__":
    run()
    check_windows()
    expected = [2, 2, 2, 2, 10, 2, 66, 2, 2, 2, 10, 2, 2, 2, 2, 2, 222, 66, 10, 2]
    for p in range(5, 13):
        for r in range(p // 2 + 2, p):
            count = check_lines(p, r)
            if count != expected.pop(0):
                raise ArithmeticError("Different count", p, r, count)
            print(p, r, "primitive pairs at positive variance, no negative pair", count)
