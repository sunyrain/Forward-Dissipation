"""Exact follow-up to screen.cpp. Standard Python 3.9+, no floating point.

Run python3 -B certify.py to read the saved survivors, or use --rebuild
to compile the C++ scan and reproduce them in a temporary directory.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import math
import os
import subprocess

HERE = Path(__file__).resolve().parent
CASES = [(p, r) for p in range(5, 11) for r in range(p//2+2, p)]
CASES += [(12, r) for r in (8, 9, 10)]
CASES += [(14, r) for r in (9, 10, 12)]
CASES += [(15, r) for r in (9, 10, 12, 14)]
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ZERO = (0, 0, 0)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def parallel(a, b):
    return cross(a, b) == ZERO


def mv(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def combine(c, u, d, v):
    return tuple(c*x + d*y for x, y in zip(u, v))


def skew_kernel(M):
    return (M[1][2]-M[2][1], M[2][0]-M[0][2], M[0][1]-M[1][0])


def pair_forms(x, y):
    """Compute a basis of the common-mean tests modulo constants and
    restriction matrices directly from starts, not from C++ lag tables."""
    p, r = len(x), len(y)
    delta = [r*x.count(i)-p*y.count(i) for i in range(5)]
    if sum(i != 0 for i in delta) < 4:
        raise ValueError("Unexpected discrepancy support.")
    k = next(i for i, d in enumerate(delta) if d)
    free = [i for i in range(5) if i != k][:3]
    E = [tuple(delta[k]*(i == j)-delta[j]*(i == k) for j in free) for i in range(5)]
    tables = [[[0]*3 for _ in range(3)] for _ in range(p//2+1)]
    for word, weight in [(x, r), (y, -p)]:
        row = [E[i] for i in word]
        for j, M in enumerate(tables):
            for u, v in zip(row, row[j:]+row[:j]):
                for a in range(3):
                    coeff = u[a]*weight
                    if coeff:
                        for b in range(3):
                            M[a][b] += coeff*v[b]
    return E, tables[0], tables[1:]


def exclude(x, y):
    E, D, forms = pair_forms(x, y)
    required = []
    binary = []
    forced = None
    for M in forms:
        u = skew_kernel(M)
        if u != ZERO:
            required.append(u)
        S = [tuple(M[a][b]+M[b][a] for b in range(3)) for a in range(3)]
        if not any(row != ZERO for row in S):
            continue
        kernel = next((z for a,b in combinations(S, 2) if (z := cross(a,b)) != ZERO), None)
        if kernel is None:
            # A real rank-one symmetric form must vanish on its kernel plane.
            forced = next(row for row in S if row != ZERO)
        else:
            if any(dot(row, kernel) for row in S):
                return "rank3"
            required.append(kernel)
            binary.append(S)

    def reject_plane(normal):
        if normal == ZERO:
            raise ArithmeticError("Invalid normal")
        if any(parallel(combine(1, u, -1, v), normal) for u, v in combinations(E, 2)):
            return "collision"
        tests = [cross(normal, axis) for axis in AXES]
        for M in forms:
            if any(dot(u, mv(M, v)) for u in tests for v in tests):
                return "lag"
        u, v = next((u,v) for u,v in combinations(tests, 2) if not parallel(u,v))
        if dot(u, mv(D, u))*dot(v, mv(D, v)) >= dot(u, mv(D, v))**2:
            return "signature"
        return None

    if forced is not None:
        return reject_plane(forced)
    if not required:
        return None
    line = required[0]
    for other in required[1:]:
        if not parallel(line, other):
            return reject_plane(cross(line, other))
    seq = [dot(a, line) for a in E]
    for word in (x, y):
        vals = [seq[i] for i in word]
        if any(vals == vals[j:] + vals[:j] for j in range(1, len(vals))):
            return "period"
    if not binary:
        return None
    # All remaining planes contain one line. On a complement, each nonzero
    # symmetric form becomes a binary quadratic C*s^2+B*st+A*t^2.
    fixed = next(i for i,z in enumerate(line) if z)
    i, j = [i for i in range(3) if i != fixed]
    f = binary[0]
    C, B, A = f[i][i], 2*f[i][j], f[j][j]
    disc = B*B - 4*A*C
    if disc == 0:
        raise ArithmeticError("Singular quotient")
    if disc < 0:
        return "nonreal"
    root = math.isqrt(disc)
    if root**2 != disc:
        # An irrational common root requires proportional rational quadratics.
        for h in binary:
            if not parallel((C,B,A), (h[i][i],2*h[i][j],h[j][j])):
                return "incompatible"
        return None
    if A:
        roots = [(2*A, -B+sign*root) for sign in (1,-1)]
    else:
        roots = [(0, 1), (B, -C)]
    if all(reject_plane(cross(line, combine(s, AXES[i], t, AXES[j]))) for s,t in roots):
        return "two_planes"
    return None


def representative_count(length, known, total, reflect, star=False):
    """Burnside check of the number of word representatives. Permute only
    new names. Use Moebius inversion on rotation periods. Count a fixed
    labeling by the cycles of a position symmetry, recording used letters.
    """
    def mobius(n):
        result = 1
        for j in range(2,n+1):
            if n % j == 0:
                n //= j
                if n % j == 0:
                    return 0
                result *= -1
        return result

    def cycle_shape(d, shift, sign, support):
        left = {i for i in range(d) if support >> i & 1}
        shape = []
        while left:
            i = next(iter(left))
            size = 0
            while i in left:
                left.remove(i)
                size += 1
                i = (shift+sign*i) % d
            shape.append(size)
        return tuple(sorted(shape))

    def fixed(shape, perm):
        totals = {int(star):1}
        for size in shape:
            labels = Counter()
            for a in range(int(star), total):
                mask, j = 0, a
                for _ in range(size):
                    mask |= 1 << j
                    j = perm[j]
                if j == a:
                    labels[mask] += 1
            nxt = Counter()
            for mask, count in totals.items():
                for bits, weight in labels.items():
                    nxt[mask | bits] += count*weight
            totals = nxt
        return sum(count for mask, count in totals.items() if
                   mask >> known == (1 << (total-known))-1 and bin(mask).count("1") >= 3)

    shapes = Counter()
    for d in range(1, length+1):
        if length % d:
            continue
        # The star has fixed center zero. Enumerate independent sets of
        # positions for the nonzero letters, including the closing edge.
        full = (1 << d)-1
        supports = [full] if not star else [
            z for z in range(1, full) if not (z & ((z<<1) | (z>>(d-1))))]
        for support in supports:
            sites = [i for i in range(d) if support >> i & 1]
            for shift in range(length):
                for sign in ([1,-1] if reflect else [1]):
                    if star and not all((support >> ((shift+sign*i)%d)) & 1 for i in sites):
                        continue
                    shapes[cycle_shape(d,shift,sign,support)] += mobius(length//d)
    ans = 0
    for perm in permutations(range(known,total)):
        for shape, coeff in shapes.items():
            if coeff:
                ans += coeff*fixed(shape, tuple(range(known))+perm)
    size = length*(2 if reflect else 1)*math.factorial(total-known)
    if ans % size:
        raise ArithmeticError("Non-integral orbit count")
    return ans//size


def parity_representatives():
    """Independent count for Section 16. Split the four labels between
    the two parities first, then explicitly take dihedral representatives.
    """
    def rename(w):
        labels = {}
        return tuple(labels.setdefault(x, len(labels)) for x in w)
    reps = set()
    for a in (1,2,3):
        left = [w for w in product(range(a), repeat=7) if len(set(w))==a]
        right = [w for w in product(range(a,4), repeat=7) if len(set(w))==4-a]
        for u, v in product(left, right):
            row = sum(zip(u,v), ())
            if any(row[j:]+row[:j]==row for j in (1,2,7)):
                continue
            reps.add(min(rename(w[j:]+w[:j]) for w in (row,row[::-1]) for j in range(14)))
    return len(reps)


def audit_pair(p, r, data, expected):
    reasons = Counter()
    unmatched = []
    previous = ""
    for line in data.decode("ascii").splitlines():
        if line <= previous:
            raise ValueError("Duplicates or ordering error")
        previous = line
        s, t = line.split()
        if len(s)!=p or len(t)!=r or set(s+t)!=set("01234"):
            raise ValueError("Bad candidate")
        reason = exclude(tuple(map(int,s)),tuple(map(int,t)))
        if reason is None:
            unmatched.append((s,t))
        else:
            reasons[reason] += 1
    if unmatched:
        raise ValueError(f"Review {len(unmatched)} unresolved candidates, e.g. {unmatched[:4]}")
    if sum(reasons.values()) != expected:
        raise ValueError("Unexpected candidate count")
    return reasons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true")
    parser.add_argument("--jobs", type=int, default=4, choices=range(1,11))
    args = parser.parse_args()
    manifest = {tuple(row[:2]):tuple(row[2:]) for line in
                (HERE/"checks"/"counts.tsv").read_text().splitlines()
                if (row := list(map(int,line.split())))}
    if set(manifest) != set(CASES):
        raise ValueError("Case list mismatch")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"screen"
        if args.rebuild:
            subprocess.run([os.environ.get("CXX","clang++"),"-std=c++17","-pthread",
                            "-O3",str(HERE/"screen.cpp"),"-o",str(exe)],check=True)
        parity_count = parity_representatives()
        total, survivors = 0, 0
        for p,r in CASES:
            count, keep = manifest[p,r]
            if p == 15:
                independent = sum(representative_count(p,1,k,True,True)
                                  * representative_count(r,k,5,False,True) for k in [3,4,5])
            elif p == 14:
                independent = parity_count * representative_count(r,4,5,False)
            else:
                independent = sum(representative_count(p,0,k,True)*representative_count(r,k,5,False)
                                  for k in [3,4,5])
            if count != independent:
                raise ValueError(f"Burnside count mismatch for {(p,r)}: {count} versus {independent}")
            data = gzip.decompress((HERE/"checks"/f"{p}-{r}.tsv.gz").read_bytes())
            if args.rebuild:
                out = Path(tmp)/"screen.tsv"
                rec = subprocess.check_output([str(exe),str(p),str(r),str(out),str(args.jobs)])
                if list(map(int,rec.split())) != [p,r,count,keep] or data!=out.read_bytes():
                    raise ValueError("Rescan differs from saved data.")
            reasons = audit_pair(p,r,data,keep)
            print(p,r,count,keep,dict(sorted(reasons.items())),flush=True)
            total += count
            survivors += keep
        print(f"PASS {total} word pairs, {survivors} second-stage candidates, zero unresolved.")
        print("C++ scan reproduced." if args.rebuild else "Read saved survivors. Use --rebuild for the C++ scan.")


if __name__ == "__main__":
    main()
