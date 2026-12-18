"""Exact finite checks for Landing-Phases.tex. Run with Python 3.10+ and SymPy."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod

import sympy as sp


def require(test, claim):
    if not test:
        raise ArithmeticError(claim)


def zero(expr, claim):
    require(sp.cancel(expr) == 0, claim)


def local_checks():
    x = sp.symbols("x", positive=True)
    s = x + 2/x - 3
    y = 3*x*(x+1)/(2*(x+2))
    # Directed rates in the physical model. For either interval normalize
    # the current terminal at one and eliminate the private interior state.
    def interior(left, right):
        return (2*left + 3*right)/(s+5)
    left = [x, 2*y/3 + interior(y, 1)/3]
    right = [2/x, 3/(2*y) + interior(1, 1/y)/2]
    for prev, following in product(left, right):
        zero(prev + following - s - 3, "discounted terminal equation")
    zero((2*y + x*y)/3 - (x + x**2)/2, "one-turn law")
    zero((s+3-x)*x-2, "lead waiting")
    zero(sp.Rational(3, 4) + interior(y, 1)/4 - y/x, "natural mixture")
    zero(x*y-x**2 - x**2*(x-1)/(2*(x+2)), "split contrast")
    gap = y**2*(1 + 2*x)/3 - x**3
    zero(gap - x**2*(x-1)**2*(2*x+3)/(4*(x+2)**2), "two-turn difference")
    zero(sp.diff(gap, x).subs(x, 1), "common mean")
    zero((sp.diff(gap, x, 2)/sp.diff(s, x)**2).subs(x, 1) - sp.Rational(5, 18),
         "variance gap")
    require(F(3, 2)/F(2, 3) == F(1, 2)/2 * 3/F(1, 3) == F(9, 4),
            "route affinities")
    print("PASS  all terminal pairings, common law, two-turn gap, and variance")


def weight(word):
    return prod(F(9, 4) if a == "S" else F(2) for seg in word for a in seg)


def evaluate(word, xs):
    """Compute the stationary joint transform without classifying the windows."""
    def segment(seg, x):
        y = 3*x*(x+1)/(2*(x+2))
        return prod(x if a == "P" else y for a in seg)
    return sum(prod(segment(word[(i+j) % len(word)], x)
                    for j, x in enumerate(xs)) for i in range(len(word))) / len(word)


def residue_family():
    """Remove the final edge, color by connectivity, then read periodic words."""
    count = 0
    for u, v in product(range(1, 65), repeat=2):
        g = gcd(u, v)
        a, b = u//g, v//g
        last = a+b-2
        graph = [set() for _ in range(a+b)]
        for t in range(last):
            i, j = t % a, a+t % b
            graph[i].add(j)
            graph[j].add(i)

        def component(start):
            seen = set()
            pending = [start]
            while pending:
                i = pending.pop()
                if i not in seen:
                    seen.add(i)
                    pending.extend(graph[i]-seen)
            return seen

        first = component(last % a)
        second = component(a+last % b)
        require(len(first | second) == a+b and not first & second, "two components")

        def word(begin, end):
            return tuple(n for i in range(begin, end)
                         for n in (2,)*(g-1)+(2+int(i in first),))

        left, right = word(0, a), word(a, a+b)
        require((len(left), len(right)) == (u, v), "phase counts")
        require(sum(left)*v != sum(right)*u, "different affinities")
        n = u+v-g
        lhs = [left[t % u] for t in range(n)]
        rhs = [right[t % v] for t in range(n)]
        require(lhs[:-1] == rhs[:-1] and sum(lhs) != sum(rhs), "first distinction")
        if g == 1:
            # At time -1 the two words disagree too. Splitting the right
            # entrance changes its first letter and preserves later visits.
            require(left[-1] != right[-1], "backward edge distinguishes")
            if right[-1] != 3:
                left, right = [5-vv for vv in left], [5-vv for vv in right]
            aa = [left[i % u] for i in range(-1, n)]
            bb = [2] + [right[i % v] for i in range(n)]
            require(aa[:-1] == bb[:-1] and aa[-1] != bb[-1], "reset prefix")
        count += 1
    print(f"PASS  {count} residue graphs and exact prefixes for u,v=1..64")


def first_passage(word, split, x):
    """Return the landing kernel and check it against every jump in the lift."""
    p = len(word)
    require(not split or word[0] == "S", "only an S can be split")
    n = p + int(split)
    states = ([("L", i) for i in range(p)] + [("R", i) for i in range(p)]
              + [("I", i) for i, w in enumerate(word) if w == "S"])
    landings = [("R", i) for i in range(p)] + ([("I", 0)] if split else [])
    moves = {z: [] for z in states}
    for i, w in enumerate(word):
        a, b, c, h = ("L", i), ("R", i), ("L", (i+1) % p), ("I", i)
        def interval(left, right, special, d):
            def pair(src, dst, r, z, count):
                moves[src].append((dst, F(r), count))
                moves[dst].append((src, F(z), -count))
            if special:
                pair(left, right, F(3, 2), F(2, 3), d)
                pair(left, h, F(1, 2), 2, d)
                pair(h, right, 3, F(1, 3), 0)
            else:
                pair(left, right, 2, 1, d)
        do_split = split and i == 0
        interval(a, b, do_split, 1)
        interval(b, c, w == "S" and not do_split, 0)

    require({j for events in moves.values() for j, _, d in events if d == 1}
            == set(landings), "positive landing set")
    y, s = 3*x*(x+1)/(2*(x+2)), x + 2/x - 3
    K = {z: [F(0)]*n for z in states}
    for i, w in enumerate(word):
        j = (i+1) % p
        a = F(3, 4) if split and i == 0 else F(1)
        b = F(3, 4) if split and j == 0 else F(1)
        body = x if w == "P" or (split and i == 0) else y
        K["L", i][i] = x*a
        K["R", i][j] = body*x*b
        if a != 1:
            K["L", i][-1] = x/4
        if b != 1:
            K["R", i][-1] = x*body/4
    for i, w in enumerate(word):
        if w != "S":
            continue
        if split and i == 0:
            K["I", i] = [(2*y+3)/(s+5)*a for a in K["R", i]]
        else:
            K["I", i] = [(2*a+3*b)/(s+5) for a, b in
                         zip(K["R", i], K["L", (i+1) % p])]
    # A negative jump needs two forward passages, with the same Laplace variable.
    for i, events in moves.items():
        hold = s + sum(rate for _, rate, _ in events)
        require(0 < sum(K[i]) < 1, "discounted stochastic row")
        for j, z in enumerate(landings):
            rhs = F(0)
            for dest, rate, d in events:
                if d == 1:
                    val = int(z == dest)
                elif d == 0:
                    val = K[dest][j]
                else:
                    val = sum(a*K[u][j] for a, u in zip(K[dest], landings))
                rhs += rate*val
            require(hold*K[i][j] == rhs, "raw first-step equation")
    return [K[z] for z in landings], len(states)*n


def split_family():
    """Use the actual landing matrices, with a separate transform at each turn."""
    checks = 0
    for q in range(2, 11):
        rows = [[F(1)] + [F(0)]*(q-1) for _ in range(2)]
        for n in range(1, 2*q):
            x = F(3*n+2, 5*n+4)
            for side, (word, split) in enumerate([("P"*(q-1)+"S", False),
                                                   ("S"+"P"*(q-2), True)]):
                K, count = first_passage(word, split, x)
                checks += count
                require(len(K) == q, "exact q landings")
                rows[side] = [sum(a*b for a, b in zip(rows[side], col)) for col in zip(*K)]
            h, k = map(sum, rows)
            require(h == k if n < 2*q-1 else h > k, "sharp common-bound prefix")
        require((F(9, 8)*4**q)**(q-1) < (F(9, 8)*4**(q-1))**q,
                "strict affinity gap")
    print(f"PASS  q=2..10, {checks} raw first-step equations and full matrix products")


def linear_family():
    def padded(word, ell):
        return tuple(seg for a in word for seg in (a,) + ("P",)*(ell-1))
    for ell in range(1, 19):
        first, second = padded(("S", "S", "PS"), ell), padded(("P", "PP"), ell)
        require((len(first), len(second)) == (3*ell, 2*ell), "phase counts")
        require(weight(first)**2 / weight(second)**3 == F(531441, 524288) > 1,
                "period affinity ratio")
        xs = [F(i+2, 2*i+5) for i in range(ell)]
        expected = sum((1+x)/2 for x in xs)*prod(xs)/ell
        require(evaluate(first, xs) == evaluate(second, xs) == expected, "joint law")
        for x in (F(1, 7), F(1, 2), F(11, 12)):
            args = [x]*(ell+1)
            gap = evaluate(first, args) - evaluate(second, args)
            formula = x**(ell+1)*(1-x)**2*(2*x+3)/(4*ell*(x+2)**2)
            require(gap == formula > 0, "first separating length")
    print("PASS  linear family L=1..18, unequal costs, joint samples and sum gaps")


def cyclic_word(ell):
    """Euler circuit on the order-(ell-1) word graph, including loops."""
    edges = {v: list(range(6)) for v in product(range(6), repeat=ell-1)}
    stack = [((0,)*(ell-1), None)]
    letters = []
    while stack:
        v, a = stack[-1]
        if edges[v]:
            b = edges[v].pop()
            stack.append(((v + (b,))[1:], b))
        else:
            stack.pop()
            if a is not None:
                letters.append(a)
    return tuple(reversed(letters))


def windows(word, ell):
    wrap = word + word[:ell-1]
    return Counter(wrap[i:i+ell] for i in range(len(word)))


def product_family():
    for ell in range(1, 6):
        letters = cyclic_word(ell)
        require(len(letters) == 6**ell and len(windows(letters, ell)) == 6**ell,
                "complete set of words")
        xs = [F(i+1, i+4) for i in range(ell)]
        for code in [("S",)*4 + ("PS",)*2, ("P",)*3 + ("PP",)*3]:
            word = tuple(code[a] for a in letters)
            frequencies = Counter(code)
            expected = Counter({v: prod(frequencies[a] for a in v)
                                for v in product(frequencies, repeat=ell)})
            require(windows(word, ell) == expected, "all joint frequencies factor")
            require(evaluate(word, xs) == prod((x+x*x)/2 for x in xs), "product law")
    print("PASS  product family L=1..5, every word counted and mapped frequencies exact")


if __name__ == "__main__":
    local_checks()
    residue_family()
    split_family()
    linear_family()
    product_family()
