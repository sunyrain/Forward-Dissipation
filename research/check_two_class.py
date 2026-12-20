"""Exact finite checks for Two-Class-Reduction.tex.

For a pair of targets we construct the available quadratic monomials
directly from positions. Total and square-sum identities are the only
additional equations. A full-rank minor modulo 101 suffices over R.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def rank(rows):
    # All entries integral. A pivot minor modulo a prime is nonzero in Q.
    basis = {}
    for row in rows:
        for j in range(len(row)):
            c = row[j] % 101
            if not c:
                continue
            if j not in basis:
                inv = pow(c,-1,101)
                basis[j] = [x*inv % 101 for x in row]
                break
            row = [(x-c*y) % 101 for x,y in zip(row,basis[j])]
    return len(basis)


def place(h,m,j):
    # X_i has coordinate 2i. Full pairs span positions 2i,2i+1.
    required = set(combinations_with_replacement(range(h),2))
    available = set()
    for s in range(m-j+1):
        copies = Counter(i % h for i in range(-s,m-s) if i != 0 and i != j)
        available.update(copies)
        required.difference_update((a,b) for a,b in tuple(required)
                                   if copies[a] and copies[b] and (a!=b or copies[a]>=2))
    check(len(available)>=h-1, "first moments")
    # The remaining single coordinate follows by subtracting from the total.
    # All z_t times the total and the sum of squares are therefore available.
    missing = list(required)
    if missing:
        rows = [[int(t in ab) for ab in missing] for t in range(h)]
        rows.append([int(a==b) for a,b in missing])
        check(rank(rows)==len(missing), f"quadratic span h={h}, m={m}, j={j}")
    return len(missing)


def placements():
    count = mixed = holes = 0
    for h in range(2,37):
        for m in sorted({h+h//2, 2*h, 2*h+1, 3*h+1}):
            for j in range(1,m+1):
                holes += place(h,m,j)
                count += 1
            # Mixed X,Y use a single marker, with either type first.
            for i in range(m+1):
                for j in range(m):
                    left = min(i,j)
                    free = {k % h for k in range(m) if k+left!=i and k+left!=j}
                    check(len(free)>=h-1, "mixed copies")
                    mixed += 1
    print("PASS",count,"target separations,",holes,"missing quadratic entries,",mixed,"mixed placements")


def budget(p):
    return p-1


def selection():
    count = windows = negative = 0
    for p in range(5,221):
        m = p//2
        for r in range(m+2,p):
            h = gcd(p,r)
            check(p>=3*h and h+r<=p, "proper gcd")
            check(2*m+1>p-1>=r-1 and r-1-m<m, "signed dimension")
            check(2*m>r-1 and r-1-(m+1)<m-1, "second separation")
            if h>=2:
                check(m>=4 and budget(p)>=6 and m>=h+1, "marker costs")
            for d in range(2,h+1):
                if h%d:
                    continue
                count += 1
                a,b = p//d,r//d
                l = a//2
                check(2*d<=budget(p) and m>=d and b>a//2, "single class selectors")
                if d<h:
                    check(m>=3*d and 4+2*(d-1)<=budget(p), "refinement")
                if b==l+1:
                    check(b-1<l+1, "negative index")
                    negative += 1
                    continue
                check(l>=2 and budget(a)+2*(d-1)<=budget(p), "new degree")
                # All possible locations of the two retained residues.
                # Use the complete pairs from the first retained position.
                # For odd a include its final pair completely as well.
                for gap in range(d):
                    copies = Counter(i%d for i in range(m))
                    if gap:
                        check(copies[0]+copies[gap]>budget(a), "two exhausted residues")
                    else:
                        check(min(copies.values())>0, "one exhausted residue")
                    windows += 1
    print("PASS",count,"divisors,",negative,"shorter negative indices,",windows,"retained gaps")


def constants():
    # Exhaust cyclic words with integer values in three letters.
    # Test both orientations by letting the second relation vanish.
    n = one = zero = 0
    letters=(-1,0,1)
    for a,b,c,d in product(letters,repeat=4):
        choices = {}
        for x,y in product(letters,repeat=2):
            choices.setdefault((x-a)*(y-b),[]).append((x,y))
        for k, pairs in choices.items():
            for word in product(pairs,repeat=4):
                if len({x for x,y in word})==1 or len({y for x,y in word})==1:
                    continue
                if any((y-c)*(word[(i+1)%4][0]-d) for i,(x,y) in enumerate(word)):
                    continue
                n += 1
                if k:
                    check((d-a)*(c-b)==k, "isolated base")
                    check(all(x==d or word[(i+1)%4][0]==d for i,(x,y) in enumerate(word)),
                          "two adjacent deviations")
                    one += 1
                else:
                    check(a==d or b==c, "two zero products")
                    zero += 1
    check(one and zero, "both alternatives sampled")
    print("PASS",n,"four-pair words,",one,"isolated and",zero,"two-zero cases")


if __name__ == "__main__":
    placements()
    selection()
    constants()
