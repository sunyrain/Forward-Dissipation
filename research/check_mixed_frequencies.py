"""Finite checks for Mixed-Frequencies.tex. Standard library only.

Exact Fourier computations in a finite field test the algebra of the
identities. The real positivity arguments and full theorem are on paper.
"""

from itertools import combinations, permutations, product
from math import gcd, isqrt
from random import Random

P = 85765681
GEN = 31


def roots(p):
    assert (P-1) % p == 0
    w = pow(GEN, (P-1)//p, P)
    z = [pow(w, k, P) for k in range(p)]
    assert len(set(z)) == p and pow(w, p, P) == 1
    return z


def rank(matrix):
    basis = {}
    for row in matrix:
        v = list(row)
        for k, u in basis.items():
            if v[k]:
                v = [(x-v[k]*y) % P for x, y in zip(v, u)]
        if any(v):
            i = next(k for k, x in enumerate(v) if x)
            r = pow(v[i], -1, P)
            basis[i] = [x*r % P for x in v]
    return len(basis)


def fourth_order():
    """Transform the stipulated repeated-slot entries of page 6 directly."""
    count = 0
    for m in range(3, 9):
        p = 2*m
        z = roots(p)
        g = [min(j, m-j)**2 for j in range(m)]
        g += [-t for t in g]
        assert all(g[j] == -g[-j] for j in range(p))
        entries = {}
        for j, v in enumerate(g):
            if not v:
                continue
            for fixed, weight in [((0, 0, 0), v), ((0, 0, m), -v)]:
                for a, b, c, d in set(permutations((*fixed, j))):
                    key = ((b-a) % p, (c-a) % p, (d-a) % p)
                    assert entries.get(key, weight) == weight
                    entries[key] = weight
        w = [4*sum(g[j]*z[-a*j % p] for j in range(p)) % P for a in range(p)]
        for a, b, c in product(range(1, p, 2), repeat=3):
            d = -(a+b+c) % p
            value = sum(v*z[(-b*i-c*j-d*k) % p] for (i, j, k), v in entries.items())
            assert (value-w[a]-w[b]-w[c]-w[d]) % P == 0
            count += 1
    return count


def shortest(p, phase):
    """Phase increments are integers modulo 101, added along a walk."""
    reach = {(0, 0): ()}
    for n in range(1, p+1):
        nxt = {}
        for (v, r), w in reach.items():
            for a, u in phase.items():
                nxt.setdefault(((v+a) % p, (r+u) % 101), w+(a,))
        offenders = [w for (v, r), w in nxt.items() if not v and r]
        if offenders:
            support = {a for a, t in phase.items()
                       if any((a+v) % p == 0 and (t+r) % 101 for v, r in reach)}
            return n, support, offenders
        reach = nxt
    return None


def rigidity(p, phase, n, support, offenders):
    """Check every support C of size n. Smaller sets lie inside these."""
    z = roots(p)
    for steps in offenders:
        for k in range(2, n-1):
            assert all(sum(u) % p not in phase for u in combinations(steps, k))
    count = 0
    special = 0
    forbidden = [k for k in range(p) if k not in support]
    for c in combinations(range(p), n):
        matrix = ([z[-a*j % p] for j in c] for a in forbidden)
        dim = n-rank(matrix)
        assert dim <= 2
        if dim == 2:
            special += 1
            assert p % n == 0
            h = p//n
            assert len({j % h for j in c}) == 1
            a = offenders[0][0]
            assert gcd(a, n) == 1
            assert support == {k for k in range(p) if (k-a) % n == 0 or (k+a) % n == 0}
            assert all(k in support or k % n == 0 for k in phase)
            v = [z[a*j % p] if j in c else 0 for j in range(p)]
            vf = [sum(v[j]*z[-k*j % p] for j in c) % P for k in range(p)]
            for steps in offenders:
                vertices = [sum(steps[:k]) % p for k in range(n)]
                mat = [[vf[(x-y) % p] for y in vertices] for x in vertices]
                assert rank(mat) == n
                assert all(sum(t != 0 for t in row) == 1 for row in mat)
        count += 1
    return count, special


def shortest_trials():
    cases = count = special = 0
    for p in range(5, 13):
        seen = set()
        for mask in range(1, 1 << ((p-1)//2)):
            ks = [j+1 for j in range((p-1)//2) if mask >> j & 1]
            if gcd(p, *ks) != 1:
                continue
            for unit in range(1, p):
                if gcd(unit, p) > 1:
                    continue
                phase = {0: 0}
                for k in ks:
                    a = (unit*k+p//2) % p - p//2
                    phase[k], phase[p-k] = a, -a
                n, support, offenders = shortest(p, phase)
                if n >= 5:
                    key = n, tuple(sorted(support)), tuple(ks)
                    if key in seen:
                        continue
                    seen.add(key)
                    a, b = rigidity(p, phase, n, support, offenders)
                    cases, count, special = cases+1, count+a, special+b
    assert special
    return cases, count, special


def harmonic_trials():
    count = 0
    rng = Random(112)
    for n in range(5, 13):
        z = roots(n)
        # Formal Laurent modes. The linear forms [1,z,z^{-1}] at a
        # set of k+2 slots generate all degree-k monomials with no reuse.
        for k in range(1, n-1):
            terms = [(i, j) for i in range(k+1) for j in range(k+1-i)]
            basis = []
            for slots in combinations(range(k+2), k):
                coeff = {(0, 0): 1}
                for l in slots:
                    nxt = {}
                    for (i, j), v in coeff.items():
                        for u, w, c in ((0, 0, 1), (1, 0, z[l]), (0, 1, z[-l])):
                            key = i+u, j+w
                            nxt[key] = (nxt.get(key, 0) + v*c) % P
                    coeff = nxt
                basis.append([coeff.get(t, 0) for t in terms])
            assert rank(basis) == len(terms)
            count += len(terms)
        for h in range(2, 8):
            # Ratios zeta except at a single index. Verify the two
            # equations with l=2 and 3 cannot vanish simultaneously.
            for _ in range(12):
                u, xi = rng.randrange(1, P), rng.randrange(1, P)
                x = [u]
                for _ in range(h-1):
                    x.append(x[-1]*xi % P)
                ratios = [xi]*(h-1)+[z[1]*u*pow(x[-1], -1, P) % P]
                val = [sum(pow(t, n, P)*pow(r, l, P) for t, r in zip(x, ratios)) % P
                       for l in (2, 3)]
                assert any(val) or ratios[-1] == xi
                count += 1
    return count


def integer_kernel():
    """Exhaust the subgroup generated by the short integer-zero words."""
    count = 0
    for N in range(5, 14):
        for h in range(1, 7):
            p = N*h
            for m in range(1, (N-1)//2+1):
                steps = {(v+l*N) % p: v for v in {1, -1, m, -m} for l in range(h)}
                reachable = {(0, 0)}
                short = set()
                for _ in range(2*m+1):
                    reachable = {((a+k) % p, b+t) for a, b in reachable for k, t in steps.items()}
                    short |= {a for a, b in reachable if b == 0}
                assert gcd(p, *short) == N
                n = (N+m-1)//m if m <= 2 else None
                path = shortest(p, steps)
                assert path and (n is None or path[0] == n)
                assert path[0] <= N//m+2*m
                count += 1
    return count


def harmonic_cutoff():
    """Check both signs of (14) and recover the low frequencies exactly."""
    count = 0
    rng = Random(45)
    for n in range(6, 19):
        z, lam = roots(n), GEN
        for U in range(1, n//2+1):
            mode = [rng.randrange(P) if min(t, n-t) < U else 0 for t in range(n)]
            ref = [x*pow(lam, -t if t < U else n-t, P) % P for t, x in enumerate(mode)]
            y = [sum(x*z[-l*t % n] for t, x in enumerate(mode)) % P for l in range(n)]
            yp = [sum(x*z[-l*t % n] for t, x in enumerate(ref)) % P for l in range(n)]
            for m in range(U-n, n-U+1):
                f = sum(y[l]*z[l*m % n] for l in range(n)) % P
                g = sum(yp[l]*z[l*m % n] for l in range(n)) % P
                assert f == g*pow(lam, m, P) % P
                if U <= m % n <= n-U:
                    assert f == g == 0
                count += 1
    return count


def arc_trials():
    count = 0
    for n in range(6, 19):
        for b in range(1, min(n//3, 5)+1):
            for mixed in combinations(range(n), b):
                marked = set(range(n))-set(mixed)
                gaps = [min((j-i) % n or n for j in marked) for i in marked]
                assert max(gaps) <= b+1 and sum(gaps) == n
                assert sum(t == 1 for t in gaps) >= n-2*b
                for k in range(2, b+2):
                    good = [i for i in marked if (i+1) % n in marked and (i+k) % n in marked]
                    assert len(good) >= n-3*b
                    count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active.")
    assert all(P % k for k in range(2, isqrt(P)+1))
    print(f"Repeated four-slot Fourier identities: {fourth_order()}")
    cases, masks, special = shortest_trials()
    print(f"Shortest lists: {cases} families, {masks} supports, {special} two-dimensional cases")
    print(f"Harmonic coefficients and shift tests: {harmonic_trials()}")
    print(f"Integer-zero subgroups: {integer_kernel()}")
    print(f"Frequency cutoffs: {harmonic_cutoff()}")
    print(f"Marked arcs across mixed residues: {arc_trials()}")


if __name__ == "__main__":
    main()
