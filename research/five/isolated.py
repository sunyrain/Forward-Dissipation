"""Exact checks for the 15-position isolated pair and the 5 vs 4 reduction.

Run from any directory using Python 3.9+. Uses the plane test in certify.py.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod
from certify import exclude


def necklaces(n):
    """Every nonconstant primitive ternary necklace with isolated nonzeros."""
    def gen(w):
        if len(w) == n:
            if all(w < w[i:]+w[:i] for i in range(1,n)):
                yield w
            return
        for a in ([0] if w[-1] else [0,1,2]):
            yield from gen(w+(a,))
    yield from gen((0,))


def monomial(w, offsets):
    return sum(prod(w[(i+j) % len(w)] for j in offsets) for i in range(len(w)))


def phase_check():
    # A varying line with three letters at one phase of the period-three case.
    # No primitivity or ordering condition is needed.
    total = kept = 0
    for w in product(range(3), repeat=5):
        for z in product(range(3), repeat=4):
            total += 1
            d = [4*w.count(i)-5*z.count(i) for i in range(3)]
            if 0 in d:
                continue
            v = (0,d[2],-d[1])
            x, y = tuple(v[i] for i in w), tuple(v[i] for i in z)
            def diff(j):
                return 4*monomial(x,(0,j))-5*monomial(y,(0,j))
            if not diff(1) and not diff(2):
                kept += 1
                if diff(0) <= 0:
                    raise ValueError("Nonpositive line", w,z)
    if (total,kept)!=(19683,120):
        raise ArithmeticError("Different phase counts")
    print("Phase reduction", total, "pairs,", kept, "survivors, all positive", flush=True)


def profile(w):
    # Frequencies and coefficients of a^2, ab, b^2 at each nontrivial lag.
    n = len(w)
    lags = []
    for j in range(2,8):
        c = [0,0,0]
        for i,u in enumerate(w):
            v = w[(i+j)%n]
            if u and v:
                c[u+v-2] += 1
        lags.append(tuple(c))
    return w,w.count(1),w.count(2),lags


def compatible(left,right,r,stats):
    for (w,u,v,lag), (z,s,t,other) in product(left,right):
        a, b = r*v-15*t, 15*s-r*u
        if not a or not b or a==b:
            continue
        # Slots one step apart have product zero by isolation.
        for (h,i,j), (k,l,m) in zip(lag,other):
            if (r*h-15*k)*a*a + (r*i-15*l)*a*b + (r*j-15*m)*b*b:
                break
        else:
            stats['lag'] += 1
            x,y = tuple((0,a,b)[i] for i in w),tuple((0,a,b)[i] for i in z)
            if any(r*monomial(x,J) != 15*monomial(y,J) for J in MULTI):
                continue
            stats['scalar'] += 1
            # Swapping the two names leaves the actual comparison unchanged.
            if w+z > tuple(0 if i==0 else 3-i for i in w+z):
                continue
            yield w,z,x,y


MULTI = [(0,)+t for k in (2,3) for t in combinations(range(2,8), k)
         if all(b-a > 1 for a,b in zip(t,t[1:]))]


def reduce_row(row, pivots):
    """Exact elimination over Q by integer row operations."""
    for i, base in sorted(pivots.items()):
        if row[i]:
            c = row[i]
            row = tuple(base[i]*v - c*u for u,v in zip(base,row))
            scale = gcd(*row)
            if scale > 1:
                row = tuple(v//scale for v in row)
    return row


def merge(x,y):
    # The second affine test Y is zero on the two exceptional letters.
    # Use equations with one Y and at most three X slots. Every equality
    # forced on the other Y entries is an equality of actual labels.
    sites = [(w,i,c) for w,c in ((x,len(y)),(y,-len(x))) for i,t in enumerate(w) if not t]
    system = {}
    n = len(x)//2 + 1
    for center in range(n):
        for size in range(4):
            for slots in combinations([i-center for i in range(n) if i != center],size):
                row = tuple(c*prod(w[(i+j)%len(w)] for j in slots) for w,i,c in sites)
                row = reduce_row(row,system)
                if any(row):
                    system[next(i for i,a in enumerate(row) if a)] = row
    # Quotient by the row space using equality tests, never comparing
    # the sizes of normalized remainders.
    classes = []
    for i in range(len(sites)):
        for j in range(i):
            diff = tuple((k==i)-(k==j) for k in range(len(sites)))
            if not any(reduce_row(diff,system)):
                classes.append(classes[j])
                break
        else:
            classes.append(max(classes,default=-1)+1)
    return classes


def assignments(k):
    """All partitions of k classes into three nonempty unnamed letters."""
    def gen(w,used):
        if k-len(w) < 3-used:
            return
        if len(w)==k:
            yield w
            return
        for a in range(min(3,used+1)):
            yield from gen(w+(a,),max(used,a+1))
    yield from gen((),0)


def check(r,left):
    right = list(map(profile,necklaces(r)))
    stats, reasons = Counter(), Counter()
    for w,z,x,y in compatible(left,right,r,stats):
        classes = merge(x,y)
        k = max(classes)+1
        stats['largest'] = max(k, stats['largest'])
        pos = iter(classes)
        # -2 indexes letter 3 and -1 indexes letter 4 in the extended palette.
        template = [next(pos) if a==0 else a-3 for a in w+z]
        for v in assignments(k):
            stats['partitions'] += 1
            palette = v + (3,4)
            pair = tuple(palette[i] for i in template)
            u,t = pair[:15],pair[15:]
            if sum(r*u.count(i)!=15*t.count(i) for i in range(5))<4:
                reasons['support'] += 1
                continue
            reason = exclude(u,t)
            if not reason:
                raise ValueError("Unresolved comparison", u,t)
            reasons[reason] += 1
    result = (len(right),stats['lag'],stats['scalar'],stats['largest'],stats['partitions'])
    print(r, result, dict(sorted(reasons.items())), flush=True)
    return result


if __name__ == '__main__':
    phase_check()
    first = list(map(profile,necklaces(15)))
    print(len(first), "long necklaces. Columns are short necklaces, lag matches, scalar matches,"
          " maximum classes and partitions tested.", flush=True)
    expected = {9:(56,6,6,8,1869), 10:(99,54,30,9,3184),
                12:(335,6,6,11,37576), 14:(1161,2,2,13,261625)}
    if len(first) != 2182:
        raise ArithmeticError("Wrong long necklace count")
    for r, counts in expected.items():
        if check(r,first) != counts:
            raise ArithmeticError(f"Different isolated-pair counts at {r}")
