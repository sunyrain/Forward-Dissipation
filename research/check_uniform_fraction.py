#!/usr/bin/env python3
"""Finite checks for Uniform-Fraction.tex, using integer arithmetic only.

The support and lift checks work directly with residue classes. The last
test uses a finite field to test the cutoff with no rounding decisions.
No finite check replaces the spectral or identification proofs.
"""

from collections import Counter, deque
from math import gcd
from random import Random


def band(left, right, t):
    """Bitset for a cyclic interval of length strictly less than t."""
    assert 0 < right - left + 1 < t
    w = ((1 << (right - left + 1)) - 1) << (left % t)
    return (w & ((1 << t) - 1)) | (w >> t)


def check_intervals():
    comparisons = 0
    for d in range(1, 9):
        for e in range(1, d + 1):
            for t in (511*d, 511*d + e):
                for k in range(1, 8*d + 1):
                    for ell in range(1, 8*d + 1):
                        a, b = 1 - ell - d, k + d - 1
                        assert (band(a-e, b, t) & band(a, b+e, t)) == band(a, b, t)
                        # Test the entire union over possible offsets j at once.
                        left, right = 19*d+1, t-19*d-1
                        extra = band(left+a, right+d, t)
                        ordinary = band(a-d, b+d, t)
                        assert not (ordinary & extra)
                        comparisons += 1
    return comparisons


def check_growth():
    """All symmetric generating sets through order 20, including involutions."""
    graphs = 0
    for n in range(2, 21):
        for mask in range(1, 1 << (n//2)):
            steps = {0}
            for a in range(1, n//2+1):
                if mask >> (a-1) & 1:
                    steps.update((a, n-a))
            if gcd(n, *steps) > 1:
                continue
            ball, j = {0}, 0
            while len(ball) < n:
                old = len(ball)
                ball = {(a+b) % n for a in ball for b in steps}
                j += 1
                if len(ball) < n:
                    assert 3*len(ball) >= (2*j+1)*len(steps)
                    assert 3*(len(ball)-old) >= 2*len(steps)
            assert j <= 2 or 2*j*len(steps) <= 3*n
            graphs += 1
    return graphs


def check_radii():
    """Use the integer k at each j, and sum the exact T_j numerators."""
    radii = 0
    for n in range(500, 2501):
        a, b = n//12, n//4-1
        assert 19*33*(2*a+1) > 100*n and 2*b < n//2
        total = 0
        denominator = 184*n*n
        num, den = 1, 1
        direct = n <= 568 or n in (750, 1024, 1500, 2048, 2500)
        for j in range(a, b):
            k = (n-2*j)//4 - 1
            assert k > 0 and j+2*k < n//2
            s = 33*(n-2*j-6)  # denominator 200 n
            assert 16*n < s <= 66*(2*k+1)
            t = 126*s         # denominator 184 n^2
            assert t*20 < denominator
            if direct:
                num *= denominator + t
                den *= denominator
            total += t
            radii += 1
        assert 100*100*total > 228*105*denominator
        if direct:
            assert 2*num > 19*den
    return radii


def lift(p, steps):
    """Compare paths after reducing height modulo the largest step."""
    u = max(steps.values())
    e = max(a for a in steps if steps[a] == u)
    assert gcd(p, *steps) == 1 and gcd(*steps.values()) == 1

    def canonical(a, z):
        k, r = divmod(z, u)
        return (a-k*e) % p, r

    fibers = Counter(canonical(a, b) for a, b in steps.items())
    assert max(fibers.values()) <= 3
    # Rational phases recorded as exponents modulo p*251. Increase the
    # denominator by u when dividing the largest-step phase by u.
    modulus = p*251
    eta = {a: (19*a*251 + 7*b*p) % modulus for a, b in steps.items()}
    xi = {a: (u*eta[a]-b*eta[e]) % (u*modulus) for a, b in steps.items()}
    assert not xi[e]
    paths = {(0, 0): ()}
    values = {(0, 0): 0}
    q = deque([(0, 0)])
    while q:
        v = q.popleft()
        for a, b in steps.items():
            w = canonical(v[0]+a, v[1]+b)
            weight = (values[v]+xi[a]) % (u*modulus)
            if w not in paths:
                paths[w] = paths[v]+(a,)
                values[w] = weight
                q.append(w)
            else:
                # Includes all shortest-path ties and comparisons with
                # an extra step, even when the step itself vanishes.
                assert weight == values[w]
    h = sum(z == 0 for _, z in paths)
    assert len(paths) == u*h and not p % h
    n = p//h
    assert {(a, 0) for a in range(0, p, n)} == {v for v in paths if v[1] == 0}
    assert all((canonical(0, z) in paths) == (z % n == 0) for z in range(2*p+1))
    t = max(map(len, paths.values()))
    assert t <= 2 or 2*t*len(fibers) <= 3*u*h
    for v, weight in values.items():
        for w, value in values.items():
            assert values[canonical(v[0]+w[0], v[1]+w[1])] == (weight+value) % (u*modulus)

    # Construct the corrected path to (0,n).
    path = paths[canonical(0, n)]
    k, rem = divmod(n-sum(steps[a] for a in path), u)
    assert not rem
    path += ((e if k >= 0 else -e) % p,)*abs(k)
    assert sum(path) % p == 0 and sum(steps[a] for a in path) == n
    assert sum(eta[a] for a in path) % modulus != 0
    assert u*len(path) <= n+2*t*u

    # Independent BFS on the original lift, without height reduction.
    sphere, seen = {(0, 0)}, {(0, 0)}
    for length in range(1, len(path)+1):
        sphere = {((x+a) % p, z+b) for x, z in sphere for a, b in steps.items()} - seen
        seen.update(sphere)
        if any(x == 0 and (7*z) % 251 for x, z in sphere):
            assert n <= u*length <= n+2*t*u
            return n, len(paths), len(steps)
    raise AssertionError("No disagreement found in the predicted range")


def check_lifts():
    rng = Random(126)
    count = strict = edges = 0
    for order in range(7, 14):
        for m in range(1, 7):
            p = order*m
            for u in range(1, 4):
                for trial in range(5):
                    data = {0: 0, 1: 1, p-1: -1, u: u, p-u: -u}
                    for a in range(p):
                        b = (a+u) % order-u
                        if abs(b) <= u and rng.randrange(6) < trial:
                            data[a], data[-a % p] = b, -b
                    n, size, r = lift(p, data)
                    assert n % order == 0
                    count += 1
                    strict += (n > order)
                    edges += size*r
    assert 0 < strict < count
    return count, strict, edges



def check_slots():
    count = 0
    for n in (492, 510, 511, 512, 513, 730, 1024, 1535, 2048, 4096):
        for h in range(1, 10):
            p = n*h
            for gap in range(1, (p-1)//511+1):
                for d in sorted({1, (gap+1)//2, gap-1, gap} - {0}):
                    if p-d < 511*gap:
                        continue
                    b = 2*gap//h
                    for k in range(1, b+2):
                        cutoff = 24+k+4+(d+h-1)//h
                        left, right = k*h+1+24*h, p-d
                        for r in range(h):
                            first = left+(r-left) % h
                            assert len(range(first, right, h)) >= n-cutoff+2
                            count += 1
                        assert 12*cutoff*h+12*gap < p
                        assert 2*cutoff < n-3*b
    return count


def check_modes():
    """Double readings (17) using direct powers of finite-field elements."""
    prime = 65537
    rng = Random(512)
    modes = 0
    for n in (512, 1024):
        zeta = pow(3, (prime-1)//n, prime)
        lam = 3
        assert pow(zeta, n//2, prime) == prime-1 and pow(lam, n, prime) != 1
        cutoff = 32
        coeff = {a: rng.randrange(1, prime) for a in range(1-cutoff, cutoff)}

        def word(v):
            return sum(c*pow(v, a, prime) for a, c in coeff.items()) % prime

        def evaluate(y, z):
            acc = 0
            for value in reversed(y):
                acc = (acc*z+value) % prime
            return acc

        grid = [pow(zeta, i, prime) for i in range(n)]
        y, yp = [word(v) for v in grid], [word(lam*v) for v in grid]
        for m in range(cutoff-n, n-cutoff+1):
            z = grid[m % n]
            a = evaluate(y, z)
            ap = evaluate(yp, z)
            assert a == pow(lam, m, prime)*ap % prime
            if cutoff <= abs(m) <= n-cutoff:
                other = m-n if m >= 0 else m+n
                assert pow(lam, m, prime) != pow(lam, other, prime)
                assert a == ap == 0
                # A forbidden coefficient passes one comparison but fails
                # the other. Add a single unit in that Fourier mode.
                u = pow(lam, -m, prime)
                assert (a+1) % prime == pow(lam, m, prime)*(ap+u) % prime
                assert (a+1) % prime != pow(lam, other, prime)*(ap+u) % prime
            else:
                assert a and ap
            modes += 1
    return modes


def main():
    print(f"Directed intervals: {check_intervals()}")
    print(f"Symmetric graphs: {check_growth()}")
    print(f"Annular radii: {check_radii()}")
    count, strict, edges = check_lifts()
    print(f"Lifted groups: {count}, larger quotient order: {strict}, directed edges: {edges}")
    print(f"Slot counts: {check_slots()}, Fourier readings: {check_modes()}")


if __name__ == "__main__":
    main()
