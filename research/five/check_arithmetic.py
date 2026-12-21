"""Independent finite checks of the scalar and local arguments. Python 3.9+."""
from itertools import product
from math import comb, isqrt


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def prime_circle():
    bounds = missing = 0
    for p in range(5, 1000, 2):
        if not prime(p):
            continue
        s = p//2
        for d in range(2, p-1):
            k = (p-2)//d+1
            a = k*d-p+1
            assert 0 <= a < d and comb(d, a) % p
            if d <= s:
                assert a+k <= s+1
            else:
                assert k == 2 and a < p-1
            bounds += 1
    # Exhaust the finite-field last step of section 4 for small primes.
    for p in (5, 7):
        for n in range(p//2+2, 2*p):
            if n == p:
                continue
            for w in product((0,1,2), repeat=n):
                if w[0] != 1 or 2 not in w:
                    continue
                u, v = w.count(1), w.count(2)
                for z in range(p):
                    s = (u+z*v) % p
                    missing += 1
                    if (u*(s-1)) % p or (v*(s-z)) % p:
                        continue
                    assert any(sum((1 if w[i]==1 else z if w[i]==2 else 0)
                                   for i in range(n) if w[(i+j)%n] == letter) % p
                               for letter in (1,2) for j in range(1,n))
    print(f"PASS {bounds} degree bounds at primes below 1000 and {missing} missing-letter configurations.")


def check_blocks(N, p, d, degrees, window):
    assert max(degrees) <= d and sum(degrees) == N-1
    assert sum(d+1-k for k in degrees) <= window
    q = list(degrees)
    while any(q):
        assert sum(t % p for t in q) == p-1
        q = [t//p for t in q]


def powers():
    blocks = tangent = special = 0
    for p in range(2, 225):
        if not prime(p):
            continue
        N = p*p
        while N <= 50000:
            L = N//p
            for d in range(L,N//2):
                h, b = divmod(d,L)
                if p == 3:
                    slots = [L,L,L-1]
                else:
                    k = (p-2)//h+1
                    if k*h > p-1:
                        slots = [h*L]*(k-1) + [(p-(k-1)*h)*L-1]
                    elif b < (L-1)//k:
                        slots = [h*L]*k + [L-1]
                    elif h == 1:
                        special += 1
                        continue
                    else:
                        slots = [h*L+(L-1)//k]*k
                check_blocks(N,p,d,slots,N//2+1)
                blocks += 1
            if p == 3:
                for d in range(L,N):
                    slots = [L,L,L-1] if d < 2*L else [2*L,L-1]
                    check_blocks(N,p,d,slots,N+1)
                    tangent += 1
            N *= p
    for p in (2,3,5,7,11):
        for v in range(1,32):
            D = p**v
            if p == 2:
                assert D//2 >= v
            elif D < 4*v+2:
                assert D in (3,5,9)
    print(f"PASS {blocks} disjoint-block choices through length 50000, {special} high-digit cases set aside.")
    print(f"PASS {tangent} tangent test choices and small-multiplicity bounds.")


def special_five():
    count = 0
    for w in product(range(5),repeat=5):
        # Here L=5, so b >= (L-1)/4=1. Constant functions were already handled
        # by the disjoint blocks. The fourth-order test alone cannot reject them.
        if len(set(w)) == 1:
            continue
        # Two copies of each offset, never a third copy.
        from itertools import combinations
        if all(sum(w[(i+j[0])%5]*w[(i+j[1])%5]*w[(i+j[2])%5]*w[(i+j[3])%5]
                   for i in range(5)) % 5 == 0 for j in combinations(range(10),4)):
            assert sum(x!=0 for x in w) == 1
            count += 1
    assert count == 20
    for c in range(1,5):
        for t in product(range(5),repeat=5):
            vals = [c*i + 5*t[i] for i in range(5)]
            assert sum((vals[(i+1)%5]-x)**2 for i,x in enumerate(vals)) % 25 == (-5*c*c)%25
    print("PASS the 20 single-site exceptions over F5 and 12500 lifts modulo 25.")


def linear_transfer():
    # Exhaust the placements of a selector times a recurrence. A monomial
    # with at most one repeated phase can be read in at most t+1 slots.
    for t in (3,9,27,81):
        for start in range(t):
            for repeated in range(t):
                sites = list(range(start,start+t-1))+[repeated]
                occ = [j%t for j in sites]
                order = sorted((a-repeated)%t for a in occ)
                if order[0] == order[1]:
                    order[1] += t
                assert len(set(order))==len(order) and max(order) <= (3*t)//2
    print("PASS rotated selector and recurrence placements at periods 3, 9, 27 and 81.")


def parity_checks():
    from itertools import combinations
    from math import prod
    # Section 16. Test every remaining pair of polynomial coefficients
    # over the prime field after the autocorrelation degree bound.
    tested = survived = 0
    for p in (5,7):
        s = (p-1)//2
        polynomials = [tuple(sum(a*pow(i,j,p) for j,a in enumerate(coeff)) % p
                             for i in range(p)) for coeff in product(range(p), repeat=s)]
        def signature(f):
            return tuple(sum(prod(f[(i+2*j)%p] for j in offsets) for i in range(p)) % p
                         for k in range(1,s+2) for offsets in combinations(range(s+1),k)
                         if offsets[0] == 0)
        def opposite(values):
            return tuple(-v % p for v in values)
        by_signature = {}
        for f in polynomials:
            by_signature.setdefault(signature(f),[]).append(f)
        for sig, fs in by_signature.items():
            tested += len(fs)*len(polynomials)
            for f,g in product(fs,by_signature.get(opposite(sig),[])):
                if len(set(f+g)) >= p:
                    continue
                even = tuple(f[i]*g[(i+1)%p] % p for i in range(p))
                odd = tuple(g[i]*f[(i+1)%p] % p for i in range(p))
                if signature(even) == opposite(signature(odd)):
                    assert len(set(f)) == len(set(g)) == 1
                    survived += 1
    assert survived == 5**2 + 7**2
    print(f"PASS {tested} parity polynomial pairs over F5 and F7, {survived} constant pairs remain with fewer than p values.")

    # Section 18. A binary word with constant nonzero-lag autocorrelation
    # cannot have a nonconstant partner with constant cross-correlation.
    checked = 0
    for r in range(2,10):
        words = [x for x in product(range(2),repeat=r) if 0 < sum(x) < r]
        def flat(x,y,start):
            return len({sum(x[i]*y[(i+j)%r] for i in range(r)) for j in range(start,r)}) == 1
        for x in words:
            if flat(x,x,1):
                for y in words:
                    assert not flat(x,y,0)
                    checked += 1
    print(f"PASS {checked} nonconstant binary pairs with flat off-zero autocorrelation on the first word.")

    # Section 19. A nonzero shift permutes the prime circle in one cycle.
    # The intersection k is therefore forbidden, while 2*k-p is a lower bound.
    checked = 0
    for p in range(5,1000):
        if not prime(p):
            continue
        for k in range(1,p):
            opts = {k*h % p for h in range(3) if 2*k-p <= k*h % p < k}
            assert len(opts)==1
            assert ((p-1)*next(iter(opts))==k*(k-1)) == (k in (1,p-1))
            checked += 1
    print(f"PASS {checked} marker-count bounds at odd primes from 5 through 997.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python -O.")
    prime_circle()
    powers()
    special_five()
    linear_transfer()
    parity_checks()
