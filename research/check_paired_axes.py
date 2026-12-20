"""Exact finite checks for Paired-Axes.tex, using only the standard library.

Checks cover the modular expansion and its two endpoint orientations, the
one-step rank increment over F_2, sparse deletion and progression bounds,
and direct averages on small cyclic lists. They do not certify arbitrary lengths.
"""
from collections import defaultdict
from itertools import combinations, product
from math import gcd


def rotate(word, i):
    j = i % len(word)
    return word[j:] + word[:j]


def necklaces(n, letters):
    for word in product(letters, repeat=n):
        if all(word < rotate(word, i) for i in range(1, n)):
            yield word


def valuation(n, prime):
    l = 0
    while n % prime == 0:
        l += 1
        n //= prime
    return l


# Symbols are 0=g, 1=u, 2=w, 3=f. A merged symbol in the projection is 0.
def expand(word, t, prime, alpha, beta):
    d = len(word) // t
    k, l = d // 2, valuation(d, prime)
    assert 1 <= l <= k
    modulus = prime ** (l+1)
    lam = 1-alpha-beta
    # Each of u,w has value one for the test along its own axis.
    # f = alpha u + beta w + lam g has second coordinate zero.
    x = 0, 1, 0, alpha
    y = -beta * pow(lam, -1, modulus) % modulus, 0, 1, 0
    assert (beta + lam*y[0]) % modulus == 0
    assert (x[3]-alpha*x[1]-beta*x[2]-lam*x[0]) % modulus == 0
    length = k*t
    projected = tuple(0 if a == 3 else a for a in word)
    blocks = [rotate(projected, i)[:length] for i in range(t)]
    assert len(set(blocks)) == t

    # Keep a separate coefficient for each original rotation class.
    classes = defaultdict(lambda: defaultdict(int))
    raw, last_x, first_y = (defaultdict(int) for _ in range(3))
    for i in range(len(word)):
        actual = rotate(word, i)
        slots = [j for j in range(length) if actual[j] == 3]
        for changes in range(min(l, len(slots))+1):
            unit = pow(lam, len(slots)-changes, modulus)
            for sites in combinations(slots, changes):
                for values in product((1, 2), repeat=changes):
                    out = list(blocks[i % t])
                    weight = unit
                    for j, val in zip(sites, values):
                        out[j] = val
                        weight *= alpha if val == 1 else beta
                    out = tuple(out)
                    classes[out][i % t] += weight
                    raw[out] += weight
                    last_x[out] += weight*x[actual[length]]
                    first_y[out] += weight*y[actual[-1]]

    # Even for a coefficient shared by different rotation classes, the
    # subtraction after moving the endpoint gives the chosen coefficient.
    left, right = 0, 0
    for out, coeffs in classes.items():
        if len(coeffs) <= 1:
            continue
        assert l == k
        for j, value in coeffs.items():
            base = blocks[j]
            sites = [s for s in range(length) if base[s] != out[s]]
            pos = sites[0]
            assert sites == list(range(pos, length, t))
            assert len(sites) == k and len({out[s] for s in sites}) == 1
            assert all(base[s] == 0 for s in sites)
            if out[pos] == 1:
                moved = rotate(out, pos)
                selected = last_x[moved]
                right += 1
            else:
                moved = rotate(out, pos-t+1)
                selected = first_y[moved]
                left += 1
            assert (raw[moved] - selected - value) % modulus == 0
    for j in range(t):
        assert sum(c.get(j, 0) for c in classes.values()) % modulus == d % modulus
    visible = any(v % modulus for v in raw.values())
    assert visible or any(v % modulus for law in (last_x, first_y) for v in law.values())
    return left, right, not visible


def modular():
    totals = [0, 0, 0, 0]
    for d, prime in ((2, 2), (3, 3), (4, 2), (6, 2), (8, 2)):
        for t in range(2, 5 if d <= 4 else 4):
            for base in necklaces(t, range(3)):
                if 0 not in base:
                    continue
                slots = [i for i, a in enumerate(base*d) if a == 0]
                masks = range(1, 1 << len(slots))
                if len(slots) > 5:
                    masks = [1, 3, (1 << len(slots))-1, (1 << (len(slots)//2))-1]
                for mask in masks:
                    word = list(base*d)
                    for j, pos in enumerate(slots):
                        if (mask >> j) & 1:
                            word[pos] = 3
                    for a, b in ((1, 2), (2, 1), (1, 1)):
                        result = expand(tuple(word), t, prime, prime*a, prime*b)
                        totals[0] += 1
                        for i, count in enumerate(result, 1):
                            totals[i] += count
    assert min(totals) > 0  # Includes actual failures without the extra endpoint.
    return totals


def row_basis(masks):
    """Reduced binary rows, encoded by the coordinates of their support."""
    pivots = {}
    for mask in masks:
        for j, row in pivots.items():
            if mask & (1 << j):
                mask ^= row
        if mask:
            j = mask.bit_length()-1
            for k, row in pivots.items():
                if row & (1 << j):
                    pivots[k] ^= mask
            pivots[j] = mask
    return tuple(pivots.values())


def connected(rows):
    # Pivot columns are standard basis vectors. A nonpivot column
    # ties together all pivots in its support in any direct splitting.
    reach = rows[0]
    while True:
        extended = reach
        for row in rows:
            if reach & row:
                extended |= row
        if extended == reach:
            return all(reach & row for row in rows)
        reach = extended


def rank_growth():
    checks = 0
    for n in range(4, 8):
        for word in necklaces(n, range(4)):
            if len(set(word)) < 4:
                continue
            rows = ((1 << n)-1,)
            for j in range(n):
                slot = rotate(word, j)
                x, y = (sum(1 << i for i, a in enumerate(slot) if a & c) for c in (1, 2))
                nxt = row_basis(a & b for a in rows for b in ((1 << n)-1, x, y))
                if connected(rows) and connected(nxt):
                    assert len(nxt) >= len(rows)+2
                assert len(nxt) > len(rows)
                checks += 1
                rows = nxt
                if len(rows) == n:
                    break
            assert len(rows) == n
    return checks


def sparse():
    # Any zero window can be rotated so that every one is in the initial arc.
    count = 0
    for m in range(2, 11):
        for n in range(m+2, 2*m+2):
            for word in range(1, 1 << (n-m)):
                circle = word | (word << n)
                windows = {(circle >> i) & ((1 << m)-1) for i in range(n)}
                if all((w ^ (1 << j)) in windows
                       for w in windows for j in range(m) if (w >> j) & 1):
                    assert bin(word).count("1") <= (3 if n == 2*m+1 else 2)
                count += 1
    return count


def progressions():
    count = 0
    for m in range(4, 10):
        for n in range(m+2, 2*m+2):
            for h in range(2, m//2+1):
                k = (m-1)//h + 1
                fixed = {h*j for j in range(k)}
                free = sorted(set(range(n))-fixed)
                for mask in range(1 << len(free)):
                    marks = fixed | {j for i, j in enumerate(free) if (mask >> i) & 1}
                    if any((i+d) % n in marks
                           for d in range(1, m) if d % h for i in marks):
                        continue
                    endpoints = [i for i in marks if (i+(k-1)*h) % n in marks]
                    if n % h == 0:
                        assert all(i % h == 0 for i in marks)
                    elif n <= 2*m:
                        assert marks == fixed and endpoints == [0]
                    else:
                        assert len(marks) <= k+1 and len(endpoints) <= 2
                    count += 1
    return count


def tensor_key(word, m, values):
    """All products in (1). The low base-three digit corresponds to slot zero."""
    totals = [0]*(3**(m+1))
    for i in range(len(word)):
        terms = [(0, 1)]
        for j, letter in enumerate(rotate(word, i)[:m+1]):
            symbol = 1 if letter < 2 else 2
            terms += [(index + (3**j)*symbol, value*values[letter])
                      for index, value in terms
                      if not (j == m and symbol == 2 and index % 3 == 1)]
        for index, value in terms:
            totals[index] += value
    factor = gcd(*totals)
    return tuple(v//factor for v in totals)


def comparisons():
    words = {n: list(necklaces(n, range(4))) for n in range(4, 8)}
    count = 0
    for p in range(5, 8):
        m = p//2
        for values in ((1, 2, 1, 3), (1, -1, 2, -3), (1, 2, 1, -1)):
            earlier = {}
            for r in range(m+2, p):
                for word in words[r]:
                    key = tensor_key(word, m, values)
                    earlier.setdefault(key, set()).add((r, tuple(word.count(j) for j in range(4))))
            for word in words[p]:
                key = tensor_key(word, m, values)
                for r, counts in earlier.get(key, ()):
                    assert all(r*word.count(j) == p*counts[j] for j in range(4))
                count += sum(len(words[r]) for r in range(m+2, p))
    return count


if __name__ == "__main__":
    print("Modular expansions, left and right endpoint cases, raw failures", modular())
    print("Binary-field rank steps", rank_growth())
    print("Binary windows with a gap", sparse())
    print("Admissible progressions", progressions())
    print("Primitive pairs compared by exact tensor keys", comparisons())
