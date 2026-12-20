"""Exact finite checks for Five-Active-Laws.tex. Python standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product


def eliminate(rows):
    """Return independent rows in reduced form and their pivots."""
    rows = [list(row) for row in rows]
    pivots = []
    for column in range(len(rows[0])):
        rank = len(pivots)
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        row = [F(a, rows[rank][column]) for a in rows[rank]]
        rows[rank] = row
        for i, old in enumerate(rows):
            if i != rank and old[column]:
                rows[i] = [x - old[column]*a for x, a in zip(old, row)]
        pivots.append(column)
    return tuple(tuple(row) for row in rows[:len(pivots)]), tuple(pivots)


@lru_cache(maxsize=None)
def positive(rows):
    """Check for strictly positive weights by the supports of basic feasible points."""
    # An extreme ray meets sum(weights) = 1 in one point. For r independent
    # equality rows, it is supported on at most r+1 columns. Pad with columns
    # to rank r and enumerate all such bases. Positive coverage is sufficient
    # by averaging the basic solutions.
    covered = set()
    rank = len(rows)
    if rank >= 5:
        return False
    for columns in combinations(range(5), rank+1):
        reduced, pivots = eliminate(tuple(tuple(row[k] for k in columns) for row in rows))
        if len(pivots) < rank:
            continue
        free = next(k for k in range(rank+1) if k not in pivots)
        values = [-row[free] for row in reduced]
        if all(x >= 0 for x in values):
            covered.add(columns[free])
            covered.update(columns[j] for x, j in zip(values, pivots) if x)
    return len(covered) == 5


def sign_compatible(counts, jump):
    """Letters are numbered in cyclic order. A jumping letter is a root."""
    a = jump[0]
    if len(jump) == 1:
        signs = [counts[(a+k) % 5] % 2 for k in range(1, 5)]
        return sum(i != j for i, j in zip(signs, signs[1:])) <= 1
    b = jump[1]
    return len({(counts[i] % 2) ^ (a < i < b) for i in range(5) if i not in jump}) == 1


def step(counts, constraints):
    for size in (1, 2):
        for jump in combinations(range(5), size):
            if not sign_compatible(counts, jump):
                continue
            # At least three counts are unchanged. The spread bound on either
            # side therefore limits every increase to four.
            for increments in product(range(1, 5), repeat=size):
                new = list(counts)
                for i, amount in zip(jump, increments):
                    new[i] += amount
                lo, hi = min(new), max(new)
                if hi-lo > 2 or lo+hi <= min(counts)+max(counts):
                    continue
                row = tuple(2*x-lo-hi for x in new)
                rows, _ = eliminate(constraints+(row,))
                # Frequency differences annihilate the constants as well
                # as all centered level rows. The constant is independent
                # of those rows since positive weights annihilate them.
                # A nonzero difference therefore requires rank at most three.
                if len(rows) <= 3 and positive(rows):
                    yield tuple(new), rows


def levels():
    # Use rotational symmetry to start a single jump at A or a double jump at A,B.
    roots = [((0,)*5, (), ())]
    sizes = []
    for j in range(3):
        new = []
        for counts, rows, history in roots:
            for nxt, constraints in step(counts, rows):
                if j == 0 and (not nxt[0] or any(nxt[2:])):
                    continue
                if j == 1 and counts == (1, 1, 0, 0, 0):
                    # Remaining reflection swaps A with B, and C with E.
                    if nxt > (nxt[1], nxt[0], nxt[4], nxt[3], nxt[2]):
                        continue
                new.append((nxt, constraints, history+(nxt,)))
        roots = new
        sizes.append(len(roots))
    # Two additional steps exclude transient branches. Allow a terminal
    # constant tuple at any time. We only need a necessary condition.
    for _ in range(2):
        roots = [(nxt, cons, hist) for counts, rows, hist in roots for nxt, cons in
                 (step(counts, rows) if len(set(counts)) > 1 else [(counts, rows)])]
        sizes.append(len(roots))
    assert {hist for _, _, hist in roots} == {
        ((1, 1, 0, 0, 0), (1, 1, 1, 0, 2), (2, 1, 1, 2, 2))}
    return tuple(sizes)


def blocks():
    checks = 0
    for a, c, b in ((1, 2, 6), (-4, 4, 7), (-2, 4, -5)):
        z = a+c
        q = z*z-b*b
        assert len({0, a, c, z+b, z-b}) == 5
        for size in range(2, 13, 2):
            for long in product((0, 1), repeat=size):
                L = [0, 0]
                J = [0, 0]
                pairs = []
                for j, is_long in enumerate(long):
                    t = z + (-1)**j * b
                    if is_long:
                        pairs.extend(((a, t), (c, 0)))
                        L[j % 2] += 1
                        J[j % 2] += long[(j+1) % size]
                    else:
                        pairs.append((t, 0))
                data = pairs + pairs[:2]
                vv, vu, uv, uu = 0, 0, 0, 0
                for j, (u, v) in enumerate(pairs):
                    vv += v*data[j+2][1]
                    vu += v*data[j+2][0]
                    uv += u*data[j+1][1]
                    uu += u*data[j+1][0]
                k, r = sum(L), sum(J)
                assert vv == q*r
                assert vu == q*(k-r)+a*(z*r+b*(J[0]-J[1]))
                assert uv == q*(k-r)+c*(z*r-b*(J[0]-J[1]))
                expectation = a*c*k
                for i in (0, 1):
                    t = z+(-1)**i*b
                    t_next = 2*z-t
                    expectation += c*(a*J[i] + (L[i]-J[i])*t_next)
                    expectation += t*(a*(L[1-i]-J[i])+(size//2-k+J[i])*t_next)
                assert uu == expectation
                checks += 1
    return checks


def pair_supports():
    checks = 0
    for size in (4, 5):
        target = set(range(size))
        edges = [(u, v) for u, v in product(target, repeat=2) if (u < 2) != (v < 2)]
        for n in range(3, len(edges)+1):
            for chosen in combinations(edges, n):
                left = {u for u, _ in chosen}
                right = {v for _, v in chosen}
                if min(len(left), len(right)) < 3 or (left | right) != target:
                    continue
                if len(left) == len(right) == n:
                    assert n <= 4
                    if n == 4:
                        assert {0, 1} <= (left & right)
                for a, b in product(left, right):
                    if not all(u == a or v == b for u, v in chosen):
                        continue
                    assert {a, b} == {0, 1} or (size == 4 and {a, b} == {2, 3})
                    assert a not in right and b not in left
                checks += 1
    for perm in permutations(range(4)):
        if {perm[0], perm[1]} != {2, 3}:
            continue
        steps = {(perm[(j+1) % 4]-perm[j]) % 4 for j in range(4)}
        if steps in ({1}, {3}):
            assert all(perm[perm[j]] == j for j in range(4))
    return checks


if __name__ == "__main__":
    print("Root histories through five steps", levels())
    print("Paired supports", pair_supports())
    print("Cyclic block lists", blocks())
