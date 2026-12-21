"""Enumerate the directed support graphs in Five-Law-Graphs, Sections 2–4.

Vertices are indexed 0 through 4. Each row of a graph is a bit mask of
successors. Only Python's standard library is required.
"""
from collections import Counter
from itertools import permutations

ALL = 31
SIZE = tuple(bin(a).count('1') for a in range(32))
MEMBERS = tuple(tuple(i for i in range(5) if a >> i & 1) for a in range(32))


def transpose(g):
    return tuple(sum(1 << i for i in range(5) if g[i] >> j & 1) for j in range(5))


def connected(g):
    for i in range(5):
        mask = 1 << i
        for _ in range(4):
            for j in MEMBERS[mask]:
                mask |= g[j]
        if mask != ALL:
            return False
    return True


def admissible(triples):
    """The flag bound is monotone under adding rows or edges. Prune a
    partial graph only if the lower bound already exceeds six.
    """
    rank = [min(3, s) if a not in triples else 2 for a, s in enumerate(SIZE)]
    lines = list(triples) + [a for a in range(32) if SIZE[a] == 2 and
                            all(a & ~t for t in triples)]
    flags = [(i, MEMBERS[line ^ (1 << i)], MEMBERS[ALL ^ line])
             for line in lines for i in MEMBERS[line]]
    # Complete each union by zero rows so the inner loop has fixed size.
    packed = [(i, a[0], a[1] if len(a)==2 else 5, b[0], b[1],
               b[2] if len(b)==3 else 5) for i,a,b in flags]

    def passes(g):
        for i,j,k,l,m,n in packed:
            if rank[g[i]] + rank[g[j] | g[k]] + rank[g[l] | g[m] | g[n]] > 6:
                return False
        return True

    def extend(i, rows):
        if i == 5:
            g = tuple(rows[:5])
            if connected(g) and passes(transpose(g) + (0,)):
                yield g
            return
        for row in range(1,32):
            rows[i] = row
            if i < 2 or passes(rows):
                yield from extend(i+1, rows)
        rows[i] = 0

    return lines, extend(0, [0]*6)


def singleton(g, lines):
    """A unique surviving edge after removing a line of sources and
    a line of targets gives an observable indicator. For a loop require
    that a third test can tell repetition from the other possibilities.
    """
    h = transpose(g)
    for line in lines:
        for other in lines:
            hits = [(i, g[i] & ~other) for i in MEMBERS[ALL ^ line] if g[i] & ~other]
            if len(hits) != 1:
                continue
            i, mask = hits[0]
            if SIZE[mask] != 1:
                continue
            if mask != 1 << i:
                return True
            if any(not (mask & a) and
                   (not (g[i] & ~(a | mask)) or not (h[i] & ~(a | mask))) for a in lines):
                return True
    return False


def two_lines(g, triples):
    # Intersection o, pairs b,c and d,e on the two lines.
    if len(triples) != 2:
        return False
    for o,b,c,d,e in permutations(range(5)):
        O, B, C, D, E = [1 << i for i in (o,b,c,d,e)]
        if {O|B|C, O|D|E} != set(triples):
            continue
        limits = (B|D, O|B|C, B, O|D|E, D)
        if all(not (g[i] & ~limit) for i,limit in zip((o,b,c,d,e),limits)):
            return True
    return False


def classify(g, lines, triples):
    if singleton(g, lines):
        return "indicator"
    if two_lines(g, triples):
        return "two_lines"
    if min(SIZE[a] for a in g) >= 2 or min(SIZE[a] for a in transpose(g)) >= 2:
        raise ArithmeticError(f"Graph branches everywhere {g} with triples {triples}")
    if any(all(not (g[i] & ~line) for i in MEMBERS[ALL ^ line]) for line in triples):
        return "isolated"
    if any(all(i == j or g[i] == (1 << j) for i in range(5)) for j in range(5)):
        return "star"
    raise ArithmeticError(f"Uncovered graph {g} with triples {triples}")


def main():
    for t, expected in enumerate((2514, 4548, 11622)):
        triples = (7, 25)[:t]
        lines, graphs = admissible(triples)
        stats = Counter(classify(g, lines, triples) for g in graphs)
        if sum(stats.values()) != expected:
            raise ArithmeticError("Different graph count")
        print(t, "triples", expected, "graphs", dict(sorted(stats.items())), flush=True)


if __name__ == '__main__':
    main()
