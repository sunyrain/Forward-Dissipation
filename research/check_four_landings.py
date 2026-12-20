"""Exact finite part of Four-Landings.tex. Uses only the standard library.

A pole is directed from its right-hand side to its left-hand side.
Signs always take values +1 or -1, with 0 reserved for an undetermined
leading sign after a possible cancellation. There are no angle samples.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from typing import NamedTuple


class Pole(NamedTuple):
    right: object
    left: object
    orders: tuple
    first: tuple


def uniform(word):
    return len(set(word)) == 1


def signs(g):
    return tuple(a*b for a, b in zip(g, g[1:]+g[:1]))


def interleave(a, b):
    return tuple(item for pair in zip(a, b) for item in pair)


def profiles():
    """Orders of the four diagonal resolvents and their allowable signs."""
    for v in product((-1, 0, 1), repeat=4):
        d = tuple(a-b for a, b in zip(v, v[1:]+v[:1]))
        if sorted(d) not in ([-1, -1, 1, 1], [-1, -1, 0, 2], [-2, -2, 2, 2]):
            continue
        for g in product((-1, 1), repeat=4):
            if any(o and s != -o for o, s in zip(v, g)):
                continue
            left = tuple(-s if o else s for o, s in zip(v, g))
            yield d, g, left


def normalize(signs_):
    return tuple(s*signs_[0] for s in signs_)


def canonical(z):
    return (1, 1, 1, 1) if uniform(z) else z


def state(g, h, x, y):
    # An all-positive interval for both squares imposes no matching rule.
    if uniform(g) and uniform(h):
        return None
    return canonical(g), canonical(h), normalize(x), normalize(y)


def chord_sign(pair, j):
    a, b = pair
    assert j not in pair
    return -1 if a < j < b else 1


def candidates():
    for (d, g, gl), (e, h, hl) in product(profiles(), repeat=2):
        if min(d) != min(e):
            continue
        orders = interleave(d, e)
        m = -min(d)
        full = tuple(j for j in range(8) if orders[j] == -m)
        zeros = tuple(j for j in range(8) if j not in full)
        rhs = interleave(signs(g), signs(h))
        for first in combinations(zeros, 2):
            second = tuple(j for j in zeros if j not in first)
            # Each normalized angular form has a fixed sign off its two
            # zeros. The four full products must all give the same scale.
            scale = {rhs[j]*chord_sign(first, j)*chord_sign(second, j)
                     for j in full}
            if len(scale) != 1:
                continue
            q = scale.pop()
            x = tuple(chord_sign(first, j) if j not in first
                      else q*rhs[j]*chord_sign(second, j) for j in range(8))
            y = tuple(q*rhs[j]*x[j] for j in range(8))

            def cross(a, pair):
                return tuple(-s if j in pair and (orders[j]+m) % 2 else s
                             for j, s in enumerate(a))

            xl, yl = cross(x, first), cross(y, second)
            if any(signs(a).count(-1) > 2 for a in (x, y, xl, yl)):
                continue
            yield Pole(state(g, h, x, y), state(gl, hl, xl, yl), orders, first)


def reachable(poles, reverse=False):
    out = defaultdict(list)
    for p in poles:
        a, b = (p.left, p.right) if reverse else (p.right, p.left)
        out[a].append(b)
    visited, todo = {None}, [None]
    while todo:
        for b in out[todo.pop()]:
            if b not in visited:
                visited.add(b)
                todo.append(b)
    return visited


def pairs(p):
    m = -min(p.orders)
    return p.first, tuple(j for j in range(8)
                          if j not in p.first and p.orders[j] != -m)


def reference(p):
    return p.orders.index(min(p.orders))


def midpoint(pair):
    # Units of pi/4, in the form h + k*u with u = 2*delta/pi in (0,1).
    return sum(j//2 for j in pair), sum(j % 2 for j in pair)


def direction(a, b):
    """Sign of sin(a-b), or the sign of cos(a-b) at exact parallelism."""
    h, k = a[0]-b[0], a[1]-b[1]
    low, high = sorted((h, h+k))
    assert not any(j % 4 == 0 for j in range(low+1, high))
    if k == 0 and h % 4 == 0:
        return 0, 1 if h % 8 == 0 else -1
    return (1 if (2*h+k) % 16 < 8 else -1), 0


def combine(terms):
    """Smallest order and the sign if all terms at that order agree."""
    order = min(a for a, _ in terms)
    found = {s for a, s in terms if a == order}
    return order, found.pop() if len(found) == 1 else 0


def side_sign(p, side, j):
    """Leading right sign of the form at position j divided by the reference."""
    ref = reference(p)
    if p.right is not None:
        row = p.right[side+2]
        return row[j]*row[ref]
    row = p.left[side+2]
    return row[j]*row[ref]*(-1)**(p.orders[j]-min(p.orders))


def sheet_data(p, side):
    pair = pairs(p)[side]
    a, b = pair
    m = -min(p.orders)
    # Unit directions along the midpoint and counterclockwise from it.
    main = -chord_sign(pair, reference(p))
    normal = combine(((p.orders[b]+m, side_sign(p, side, b)),
                      (p.orders[a]+m, -side_sign(p, side, a))))
    return midpoint(pair), main, normal


def axis(sheet, j):
    phi, main, (e, z) = sheet
    sine, cosine = direction(phi, (j, 1))
    if sine:
        return 0, main*sine
    return e, z*cosine


def determinant(p, sheets):
    (a, u, (i, x)), (b, v, (j, y)) = sheets
    m = -min(p.orders)
    scale = 1 if p.right is None else interleave(
        signs(p.right[0]), signs(p.right[1]))[reference(p)]
    sine, cosine = direction(b, a)
    if sine:
        return -m, scale*sine*u*v
    order, sign = combine(((i, -x*v), (j, u*y)))
    return order-m, scale*cosine*sign


def gap_ends(p, side, row):
    """Identify the endpoint approaching each gap of opposite observed signs."""
    gaps = [(i, (i+1) % 8) for i, z in enumerate(signs(row)) if z < 0]
    if not gaps:
        return ()
    matches = [perm for perm in permutations(pairs(p)[side])
               if all(j in gap for j, gap in zip(perm, gaps))]
    assert len(matches) == 1
    return matches[0]


def atoms_and_costs(p):
    """A double order forces an atom. An incoming transform may have to vanish."""
    atoms, forced = [], False
    orders = p.orders
    m = -min(orders)
    for side in (0, 1):
        d = orders[side::2]
        v = [0]
        for val in d[:-1]:
            v.append(v[-1]-val)
        spread = max(v)-min(v)
        assert spread <= 2
        atoms.append(int(spread == 2))
        if spread == 2:
            for i in range(4):
                if v[(i+1) % 4] == min(v) < v[i] and 2*i+side not in p.first:
                    forced = True
    costs = [atoms[side]+4*int(forced)+sum(m+orders[i] for i in p.first
                                         if i % 2 == side) for side in (0, 1)]
    assert min(costs) >= 2*m
    return min(atoms), *costs


class Move(NamedTuple):
    dest: int
    reward: int
    offsets: tuple
    credit: int


def opposite_sign(a, b, scale=1):
    # We travel from the left of the first pole to the right of the next.
    return int(a[1]*(-1)**a[0]*b[1]*scale < 0)


def graph(poles):
    """Use a separate vertex for a pole, and vertex 0 between mixed intervals."""
    successors = defaultdict(list)
    for j, p in enumerate(poles, 1):
        successors[p.right].append(j)
    specs = [None]
    for p in poles:
        sheets = [sheet_data(p, side) for side in (0, 1)]
        axes = [[axis(sheet, j) for j in range(4)] for sheet in sheets]
        specs.append((determinant(p, sheets), axes))

    edges = [[Move(j, 0, (0,)*4, 0) for j in successors[None]]]
    for i, p in enumerate(poles, 1):
        det, axes = specs[i]
        m = -min(p.orders)
        new = []
        for j in ([0] if p.left is None else successors[p.left]):
            angular = 4*(m-1)
            score = -det[0]
            offsets = [sum(row[k][0] for row in axes)-m for k in range(4)]
            if j:
                r = poles[j-1]
                next_det, next_axes = specs[j]
                score -= opposite_sign(det, next_det)
                for side in (0, 1):
                    row = p.left[side+2]
                    old_ends = gap_ends(p, side, row)
                    new_ends = gap_ends(r, side, row)
                    angular += sum(a == b for a, b in zip(old_ends, new_ends))
                    factor = row[reference(p)]*row[reference(r)]
                    for k in range(4):
                        offsets[k] += opposite_sign(axes[side][k],
                                                    next_axes[side][k], factor)
            if entry(p):
                assert angular >= 2
            new.append(Move(j, 4*score-angular, tuple(offsets), score))
        assert new
        edges.append(new)
    return edges


def entry(p):
    return int(p.right is not None and
               all(signs(w) == (-1,)*4 for w in p.right[:2]) and
               0 in p.orders[::2] and 0 in p.orders[1::2])


def common_atoms(poles, edges, common):
    """For every complete path, common >= 2*credit + 4*starts + 2*entries."""
    starts = [0]+[int(p.right is None) for p in poles]
    enters = [0]+[entry(p) for p in poles]
    charge = [c-4*b-2*h for c, b, h in zip(common, starts, enters)]
    # First check that avoiding every entry also avoids every adjacent pair.
    visited, todo = {0}, [0]
    while todo:
        i = todo.pop()
        if enters[i]:
            continue
        if i:
            for side in (0, 1):
                a = poles[i-1].orders[side::2]
                assert not any(a[k] < 0 and a[k-1] < 0 for k in range(4))
        for j, _, _, _ in edges[i]:
            if j not in visited:
                visited.add(j)
                todo.append(j)

    # Construct a potential, then verify each edge of the certificate directly.
    potential = [0]*len(edges)
    for _ in range(len(edges)):
        old = potential.copy()
        for i, row in enumerate(edges):
            for j, _, _, credit in row:
                potential[j] = min(potential[j], potential[i]+charge[i]-2*credit)
        if old == potential:
            break
    assert all(potential[j]-potential[i] <= charge[i]-2*credit
               for i, row in enumerate(edges) for j, _, _, credit in row)
    return min(potential), max(potential)


def bounds(edges, cost, budget, test):
    """Maximum of reward minus the tested offsets with at most the given cost."""
    # Zero is the only vertex of zero cost. Compute it last at each budget.
    n = len(edges)
    table = [[None]*n for _ in range(budget+1)]
    weights = [[(j, r-sum(a[k] for k in test)) for j, r, a, _ in row]
               for row in edges]
    for b, row in enumerate(table):
        for i in range(1, n):
            if b < cost[i]:
                continue
            tail = table[b-cost[i]]
            choices = [w+tail[j] for j, w in weights[i] if tail[j] is not None]
            if choices:
                row[i] = max(choices)
        row[0] = max([0]+[row[j] for j, _ in weights[0] if row[j] is not None])
    return table


def exclude(edges, cost, budget):
    tests = [(), (0,), (1,), (2,), (3,), (0, 1, 2, 3)]
    caps = [(idx, bounds(edges, cost, budget, idx)) for idx in tests]
    levels = [dict() for _ in range(budget+1)]
    levels[0][(0, (0,)*4)] = 0
    seen = 0
    for b, level in enumerate(levels):
        # A step from zero stays at this cost but goes to a positive-cost vertex.
        for start in (True, False):
            for (i, history), score in list(level.items()):
                if (i == 0) != start:
                    continue
                seen += 1
                assert i or score < 12 or max(history) >= 0
                c = b+cost[i]
                if c > budget:
                    continue
                for j, dr, dx, _ in edges[i]:
                    value = score+dr
                    offsets = tuple(a+t for a, t in zip(history, dx))
                    for test, table in caps:
                        cap = table[budget-c][j]
                        if (cap is None or
                                value+cap < 12+sum(1+offsets[k] for k in test)):
                            break
                    else:
                        key = (j, offsets)
                        if key not in levels[c] or levels[c][key] < value:
                            levels[c][key] = value
    return seen


def main():
    raw = list(dict.fromkeys(candidates()))
    forward, backward = reachable(raw), reachable(raw, True)
    poles = [p for p in raw if p.right in forward and p.left in backward]
    edges = graph(poles)
    counts = [atoms_and_costs(p) for p in poles]
    common, first, second = zip((0, 0, 0), *counts)
    print(f"{len(raw)} local cases, {len(forward & backward)} useful interval "
          f"states, {len(poles)} pole vertices and {sum(map(len, edges))} moves.")
    lo, hi = common_atoms(poles, edges, common)
    print(f"Checked the common-atom potential in [{lo}, {hi}].")
    for side, cost in enumerate((first, second), 1):
        seen = exclude(edges, cost, 129)
        print(f"Square {side}: excluded cost <= 129 with {seen} retained cases.")


if __name__ == "__main__":
    main()
