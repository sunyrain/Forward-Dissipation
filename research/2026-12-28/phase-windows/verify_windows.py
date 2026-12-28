"""Exact finite checks for Short transform words on periodic forward counters.

Run with Python 3 and SymPy. No external data are required. These checks do
not establish the analytic continuation or statistical estimates.
"""

from collections import Counter
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product

import sympy as S


def shortest(word):
    x = lo = hi = 0
    for step in word:
        x += step
        lo, hi = min(lo, x), max(hi, x)
    return 2*(hi-lo)-abs(x)


@lru_cache(None)
def allowed(length, sign):
    """A superset of all no-stay replacements in one monotone run."""
    if length == 1:
        return ((sign,),)
    return tuple((sign,) + middle + (sign,)
                 for middle in product((-1, 1), repeat=length-2)
                 if sign*sum(middle)+2 > 0)


def run_patterns(n):
    for x in range(-n, n+1):
        if (n-abs(x)) % 2:
            continue
        sign = 1 if x >= 0 else -1
        excess = (n-abs(x))//2
        for left in range(excess+1):
            right = excess-left
            runs = ((left, -sign), (abs(x)+excess, sign), (right, -sign))
            yield tuple((l, s) for l, s in runs if l)


def test_strict_drop():
    total = changed = 0
    for n in range(1, 16):
        for runs in run_patterns(n):
            canonical = sum(((s,)*l for l, s in runs), ())
            assert shortest(canonical) == n
            for pieces in product(*(allowed(l, s) for l, s in runs)):
                walk = sum(pieces, ())
                total += 1
                if walk != canonical:
                    changed += 1
                    assert shortest(walk) < n
    # Without a fixed first step an error can be shortest.
    assert shortest((-1, 1, 1, 1)) == 4
    print(f"shortest-length test through 15 steps: {total} cases, "
          f"{changed} strict decreases")


def concat(left, right):
    out = Counter()
    for x, a in left.items():
        for y, b in right.items():
            out[x+y] += a*b
    return out


def walk_series(n):
    X = [Counter(), Counter({(1,): 1})]
    T = [Counter(), Counter({(1,): 1})]
    for m in range(2, n+1):
        row = concat({(0,): 1}, X[m-1])
        for j in range(1, m-1):
            row += concat({(-1,): 1}, concat(X[j], X[m-1-j]))
        X.append(row)
        tot = row.copy()
        for j in range(1, m):
            tot += concat(X[j], T[m-j])
        T.append(tot)
    for m in range(1, n+1):
        assert all(sum(w) == 1 and w[-1] == 1 for w in X[m])
        assert all(sum(w) >= 1 and w[-1] == 1 for w in T[m])
        assert T[m][(1,)*m] == 1
    assert (-1, 1, 1, 1) in T[4]
    print(f"walk series through {n} steps: {sum(map(len, T))} words")
    return T

def mat_series(U, D, Q, n):
    """Independently use the equation for T rather than first-passage walks."""
    Z = S.zeros(U.rows)
    C, L = Q+U+D, U-D
    T = [Z, U]
    for m in range(2, n+1):
        cross = lambda k: sum((T[j]*T[k-j] for j in range(1, k)), Z)
        T.append(C*(T[m-1]+cross(m-1)) + L*T[m-1] - cross(m))
    return T


def eval_walks(words, u, d, q):
    n = len(u)
    out = S.zeros(n)
    alphabet = {1: u, -1: d, 0: q}
    for w, count in words.items():
        for i in range(n):
            j, val = i, count
            for step in w:
                val *= alphabet[step][j]
                j = (j+step) % n
            out[i, j] += val
    return out


def test_matrices(words):
    p = 4
    n = 2*p
    u = [3, 5, 4, 3]*2
    d = [1, 2, 1, 2]*2
    q = [-a-b for a, b in zip(u, d)]
    shift = S.eye(n)[list(range(1, n))+[0], :]
    U = S.diag(*u)*shift
    D = S.diag(*d)*shift.T
    Q = S.diag(*q)
    Y = mat_series(U, D, Q, len(words)-1)
    Z = mat_series(D, U, Q, len(words)-1)
    assert (Y[2]-U**2)*D == Q*U*D
    for k in range(1, len(words)):
        assert eval_walks(words[k], u, d, q) == Y[k]
        reflected = {tuple(-j for j in w): count for w, count in words[k].items()}
        assert eval_walks(reflected, u, d, q) == Z[k]
    code = [(u[i]*d[(i+1) % n], q[i]) for i in range(n)]
    assert len({tuple((code+code)[i:i+p]) for i in range(n)}) == p
    units = 0
    for sign in (-1, 1):
        J = S.Matrix.vstack(S.eye(p), sign*S.eye(p))
        L = S.Matrix.hstack(S.eye(p), S.zeros(p))
        for A in Y+Z:
            assert A*J == J*L*A*J
        for i, j in product(range(p), repeat=2):
            step = (j-i) % p
            if step < p-1:
                step += p
            mask = S.diag(*[int((code+code)[k:k+p] == code[i:i+p])
                            for k in range(n)])
            unit = L*mask*U**step*J
            assert unit[i, j] != 0
            unit[i, j] = 0
            assert unit == S.zeros(p)
            units += 1
    print(f"forward and reverse matrix expansions through {len(words)-1} "
          f"steps, {units} twisted matrix units passed")

def integer_log(x, base):
    out = 0
    while x >= base:
        x //= base
        out += 1
    return out


def test_interpolation(points, alphabet):
    """Select standard monomials by exact evaluation using graded lex order."""
    n = len(points)
    width = len(points[0])
    seen, retained, basis = set(), set(), {}
    queue = [(0, (0,)*width)]
    while len(retained) < n:
        deg, m = heappop(queue)
        if m in seen:
            continue
        seen.add(m)
        if any(x >= alphabet for x in m):
            continue
        values = [S.Integer(1) for _ in points]
        for j, power in enumerate(m):
            if power:
                for i, x in enumerate(points):
                    values[i] *= x[j]**power
        # Exact elimination normalized by a nonzero rational pivot.
        for pivot, vec in sorted(basis.items()):
            scalar = values[pivot]
            if scalar:
                values = [a-scalar*b for a, b in zip(values, vec)]
        if not any(values):
            continue
        pivot = next(i for i, x in enumerate(values) if x)
        basis[pivot] = [x/values[pivot] for x in values]
        retained.add(m)
        for j in range(width):
            child = list(m)
            child[j] += 1
            heappush(queue, (deg+1, tuple(child)))
    for m in retained:
        assert sum(m) <= integer_log(n**(alphabet-1), alphabet)
        assert sum(a > 0 for a in m) <= integer_log(n, 2)
        for j, a in enumerate(m):
            if a:
                parent = list(m)
                parent[j] -= 1
                assert tuple(parent) in retained


def test_windows():
    cases = 0
    for k, p in ((2, 6), (3, 4), (4, 3)):
        for pattern in product(range(k), repeat=p):
            for w in range(1, p+1):
                pts = sorted({tuple((pattern+pattern)[i:i+w]) for i in range(p)})
                test_interpolation(pts, k)
                cases += 1
    for k in (2, 3, 4):
        for w in (2, 3):
            test_interpolation(list(product(range(k), repeat=w)), k)
            cases += 1
    print(f"standard monomials on {cases} exact finite window sets")


def path_info(word):
    x = 0
    visited = [0]
    for a in word:
        x += a
        visited.append(x)
    lo, hi = min(visited), max(visited)
    if x >= 0:
        canon = (-1,)*(-lo) + (1,)*(hi-lo) + (-1,)*(hi-x)
    else:
        canon = (1,)*hi + (-1,)*(hi-lo) + (1,)*(x-lo)
    return lo, hi, canon, visited


def test_compressed_walks(words):
    """Check the whole replacement, including moved masks and reinterpolation."""
    u = [3, 3, 5, 3, 5, 5]
    n = len(u)
    shift = S.eye(n)[list(range(1, n))+[0], :]
    U, D, Q = S.diag(*u)*shift, shift.T, S.diag(*[-x-1 for x in u])
    step = {1: U, -1: D, 0: Q}
    masks = U*D
    T = mat_series(U, D, Q, len(words)-1)
    reverse = mat_series(D, U, Q, len(words)-1)
    checked = errors = 0

    def evaluate(w, mark_times):
        result = S.eye(n)
        for j in range(len(w)+1):
            if j in mark_times:
                result *= masks
            if j < len(w):
                result *= step[w[j]]
        return result

    for length in range(1, 9):
        for runs in run_patterns(length):
            base = sum(((sign,)*k for k, sign in runs), ())
            lo, hi, canon, pts = path_info(base)
            assert base == canon
            choices = [(), (lo,), (hi,), tuple(sorted({lo, 0, hi}))]
            for positions in choices:
                marks = {pts.index(i) for i in positions}
                target = evaluate(base, marks)
                W = S.eye(n)
                all_words = Counter({(): 1})
                start = 0
                for run, sign in runs:
                    if start in marks:
                        W *= masks
                    W *= step[sign]
                    all_words = concat(all_words, {(sign,): 1})
                    right = start + run
                    start += 1
                    while start < right:
                        if start in marks:
                            W *= masks
                        end = min([right] + [x for x in marks if start < x < right])
                        k = end-start
                        W *= (T if sign == 1 else reverse)[k]
                        options = {tuple(a*sign for a in w): count
                                   for w, count in words[k].items()}
                        all_words = concat(all_words, options)
                        start = end
                if start in marks:
                    W *= masks
                assert all_words.pop(base) == 1
                for alt, count in all_words.items():
                    a, b, shortest_word, _ = path_info(alt)
                    assert len(shortest_word) < length
                    weighted = evaluate(alt, marks)
                    short = evaluate(shortest_word, set())
                    displacement = sum(alt)
                    values = {}
                    for i in range(n):
                        label = tuple(u[(i+k) % n] for k in range(a, b+1))
                        j = (i+displacement) % n
                        value = weighted[i, j]/short[i, j]
                        assert values.setdefault(label, value) == value
                    W -= count*weighted
                    errors += 1
                assert W == target
                checked += 1
    print(f"full matrix replacements: {checked} products, "
          f"{errors} reinterpolated error terms")


def test_lengths():
    rows = []
    for p in (32, 64, 128, 256, 512, 1024):
        code = [3+bin(i).count("1") % 2 for i in range(p)]
        assert all(a+b == 7 for a, b in zip(code, code[p//2:]))
        assert not any(code == code[t:]+code[:t] for t in range(1, p))
        H = min(p-1, 6+4*integer_log(p, 2))
        L = 2*(1+H+1)-1
        rows.append((p, p+1, H, L, 2*p+1))
    assert rows == [(32, 33, 26, 55, 65), (64, 65, 30, 63, 129),
                    (128, 129, 34, 71, 257), (256, 257, 38, 79, 513),
                    (512, 513, 42, 87, 1025), (1024, 1025, 46, 95, 2049)]
    print("p, m, H, L, 2m-1")
    for row in rows:
        print(*row)


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions. Run Python without -O.")
    print("Phase windows | exact finite checks | SymPy", S.__version__)
    test_strict_drop()
    words = walk_series(9)
    test_matrices(words)
    test_compressed_walks(words)
    test_windows()
    test_lengths()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
