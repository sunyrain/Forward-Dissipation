"""Exact examples for Equal-Periods.tex, using only the standard library.

Reconstruct the marker averages by truncated power series, independently
compare with a direct enumeration, and check some finite combinatorics.
These checks exercise the paper argument. They do not prove the theorem.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from random import Random


def multiply(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for j, x in enumerate(f):
        for k, y in enumerate(g):
            out[j+k] += x*y
    return out


def factors(linear, power):
    out = [1]
    for factor in linear:
        for _ in range(power):
            out = multiply(out, factor)
    return out


def numerator(word, selected, jmax, kmax):
    """First multiply G by the full polynomial, as on page 9.

    Only terms up to (u^jmax,t^kmax) enter. Each monomial uses at
    most len(selected)+jmax+kmax distinct slots. The sums here are
    unnormalized, consistently with the direct check below.
    """
    width = kmax + 1
    den = [[0]*width for _ in range(jmax+1)]
    den[0][0] = 1
    for a, b in word:
        for j in range(jmax, -1, -1):
            for k in range(kmax, -1, -1):
                if j:
                    den[j][k] += a*den[j-1][k]
                if k:
                    den[j][k] -= b*den[j][k-1]
    assert len(word) > len(selected) + jmax + kmax

    out = [[0]*width for _ in range(jmax+1)]
    for i in range(len(word)):
        # The complement polynomial equals the full product with the
        # selected linear factors removed, truncated to the same box.
        val = 1
        rem = [row[:] for row in den]
        for offset, coord in selected:
            a, b = word[(i+offset) % len(word)]
            val *= (a, b)[coord]
            for j in range(jmax+1):
                for k in range(width):
                    if j:
                        rem[j][k] -= a*rem[j-1][k]
                    if k:
                        rem[j][k] += b*rem[j][k-1]
        for row, add in zip(out, rem):
            for k in range(width):
                row[k] += val*add[k]

    # Divide back from the terms computed on distinct slots.
    for j in range(jmax+1):
        for k in range(width):
            out[j][k] -= sum(den[x][y]*out[j-x][k-y]
                             for x in range(j+1) for y in range(k+1) if x or y)
    return out


def approach(g, levels, c, power, nmax):
    """Expand delta^s times the z^j coefficient, with power=s+j."""
    den = factors(([1, -b] for b in levels), power)
    num = multiply(den, g)
    # After clearing, no Taylor coefficients beyond the degree remain.
    assert len(den) < len(g) and not any(num[len(den):len(g)])
    num = num[:len(den)]
    # t=(1-delta)/c. The level c contributes exactly delta^power.
    rem = factors(([1-Fraction(b, c), Fraction(b, c)] for b in levels if b != c), power)
    out = []
    for k in range(nmax+1):
        val = sum(Fraction(num[l]*comb(l, k)*(-1)**k, c**l) for l in range(k, len(num)))
        val -= sum(rem[l]*out[k-l] for l in range(1, min(k+1, len(rem))))
        out.append(val / rem[0])
    return out


def recover(word, markers, extra, c, nmax=5):
    """Reconstruct by two successive denominator clearings, pages 9-10."""
    levels = sorted({b for _, b in word if b})
    siblings = sorted({a for a, b in word if b == c and a})
    selected = [(j, 1) for j in markers]
    if extra is not None:
        selected.append((extra, 0))
    else:
        nmax = 0
    assert len(set(j for j, _ in selected)) == len(selected)
    s = len(selected)
    q = factors(([1, a] for a in siblings), s)
    jmax = len(q) + nmax + 1
    kmax = len(levels)*(s+jmax) + 2
    g = numerator(word, selected, jmax, kmax)
    dz = [approach(row, levels, c, s+j, nmax) for j, row in enumerate(g)]
    out = []
    for n in range(int(extra is not None), nmax+1):
        cleared = multiply(q, [row[n] for row in dz])
        target = len(q)-1 + max(0, n-1)
        assert not any(cleared[target+1:jmax+1])
        out.append(cleared[target] / (q[-1]*c**len(markers)*(-1)**max(0, n-1)))
    return out


def marker_trials():
    count = 0
    rng = Random(20)
    for c in (2, -3):
        labels = [(0, c), (-2, c), (4, c), (1, 0), (3, 0), (-4, 0), (-1, 1)]
        word = [rng.choice(labels) for _ in range(101)]
        word[:7] = [(0, c), (0, c), (0, c), (3, 0), (-1, 1), (0, c), (-2, c)]
        for markers in [(), (0,), (0, 2), (0, 1, 2)]:
            shifts = [i for i in range(len(word))
                      if all(word[(i+j) % len(word)] == (0, c) for j in markers)]
            assert shifts and recover(word, markers, None, c) == [len(shifts)]
            count += 1
            for extra in (3, 4, 6):
                measured = recover(word, markers, extra, c)
                values = [Fraction(a*c, c-b) if b != c else 0
                          for a, b in (word[(i+extra) % len(word)] for i in shifts)]
                direct = [sum(v**n for v in values) for n in range(1, 6)]
                assert measured == direct
                count += len(measured)
    return count


def pair_trials():
    count = 0
    for p in range(2, 13):
        for n in range(1, p+1):
            for a in combinations(range(p), n):
                size = p // min(gcd(gcd(p, x), y) for x in a for y in a)
                assert 2*p*size >= n*n
                count += 1
    return count


def divides(f, g):
    """Monic divisor, constant coefficient first. Return None if not exact."""
    r = list(f)
    q = [0]*(len(f)-len(g)+1)
    for k in reversed(range(len(q))):
        q[k] = r[k+len(g)-1]
        for j, y in enumerate(g):
            r[k+j] -= q[k]*y
    return None if any(r) else q


def indicator_trials():
    count, cyclotomic = 0, {}
    for p in range(1, 13):
        f = [-1]+[0]*(p-1)+[1]
        for n, factor in cyclotomic.items():
            if p % n == 0:
                f = divides(f, factor)
        cyclotomic[p] = f
        for x in product(range(2), repeat=p):
            # A polynomial with coefficients x vanishes at one primitive
            # n-th root precisely when divisible by this monic factor.
            orders = {1} | {n for n in range(2, p+1) if p % n == 0
                            and divides(x, cyclotomic[n]) is None}
            support = {k for k in range(p) if p // gcd(p, k) in orders}
            period = min(j for j in range(1, p+1) if x[j:]+x[:j] == x)
            assert period == p // gcd(p, *support)
            reached, length = {0}, 0
            while len(reached) < period:
                nxt = {(u+k) % p for u in reached for k in support}
                assert nxt > reached
                reached, length = nxt, length+1
            # ceil(log2(2p^2/a^2)), using integers only.
            assert length <= 3*(2+((2*p*p-1)//len(support)**2).bit_length())
            count += 1
    return count


def placement_trials():
    count = 0
    for a in range(1, 25):
        for h in range(max(2, a), 80):
            for start in range(h):
                usable = [j % h != start for j in range(2*a)]
                if h < 2*a:
                    assert sum(usable[:h]) == h-1
                else:
                    assert any(all(usable[j:j+a]) for j in range(a+1))
                count += 1
    return count


def budget_trials():
    count = 0
    for h in range(2, 57):
        for k in (0, 1, 13, 257, 10001):
            for j in range(h):
                m = k*250000 + j*250000//h
                for l in (m-1, m, m+1):
                    p = h*l
                    d = 2+p//250000
                    if p >= 250000 and h <= d:
                        assert l >= 81 and (p-d-h+1)//h == l-2-l//250000
                        count += 1
    for s in range(10, 130):
        x = max(1536, 1 << s)
        assert 54*(2*s+5)*250000 <= 249997*x
    return count


def components(columns):
    """Exact elimination. Each dependent column joins its basis support."""
    n = len(columns)
    basis = {}
    parts = [{i} for i in range(n)]
    for i, v in enumerate(columns):
        x = [Fraction(z) for z in v]
        y = [Fraction(int(i == j)) for j in range(n)]
        for pivot, (a, b) in basis.items():
            t = x[pivot]
            if t:
                x = [z-t*w for z, w in zip(x, a)]
                y = [z-t*w for z, w in zip(y, b)]
        if any(x):
            k = next(j for j, val in enumerate(x) if val)
            basis[k] = ([z/x[k] for z in x], [z/x[k] for z in y])
        else:
            joined = set().union(*(parts[j] for j, val in enumerate(y) if val))
            for j in joined:
                parts[j] = joined
    return len(basis), {frozenset(v) for v in parts}


def tensor_trials():
    rng = Random(81)
    count = 0
    for p in range(4, 10):
        for dim in (2, 3, 4):
            x = [rng.randrange(5) for _ in range(p)]
            # Correlated and independent pairs, plus the same list up to shift.
            for y in (x[1:]+x[:1], x[::-1], [rng.randrange(5) for _ in range(p)]):
                columns = [[1] for _ in range(2*p)]
                old, prior = None, 0
                for n in range(4):
                    r, parts = components(columns)
                    assert r >= prior
                    if old:
                        for part in parts:
                            shifted = {i//p*p+(i+1) % p for i in part}
                            assert any(part <= q for q in old)
                            assert any(shifted <= q for q in old)
                    if len(parts) == 1:
                        assert r >= 1+n*(min(len(set(x+y)), dim)-1)
                    if not any(sum(row[:p])-sum(row[p:]) for row in zip(*columns)):
                        assert r+len(parts) <= 2*p
                        assert all(len(part) == 2*sum(j < p for j in part) for part in parts)
                    old, prior = parts, r
                    count += 1
                    for j, col in enumerate(columns):
                        t = (x if j < p else y)[(j+n) % p]
                        columns[j] = [w*t**k for w in col for k in range(dim)]
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active.")
    print(f"Marker averages recovered by series: {marker_trials()}")
    print(f"Generating pairs: {pair_trials()}")
    print(f"Indicator words: {indicator_trials()}")
    print(f"Placements: {placement_trials()}")
    print(f"Grouped lengths: {budget_trials()}")
    print(f"Tensor ranks and components: {tensor_trials()}")


if __name__ == "__main__":
    main()
