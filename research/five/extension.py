"""Exact comparisons at 16 and 18. Pass --rebuild for both C++ first passes."""

import argparse
import gzip
import os
import subprocess
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from certify import audit_pair, exclude, representative_count
from isolated import assignments, merge, monomial, necklaces


def grouped(n, m):
    groups = defaultdict(list)
    for w in necklaces(n):
        lag = []
        for j in range(2, m + 1):
            c = [0] * 3
            for i, u in enumerate(w):
                v = w[(i + j) % n]
                if u and v:
                    c[u + v - 2] += 1
            lag.append(tuple(c))
        groups[w.count(1), w.count(2)].append((w, lag))
    return groups


def match(p, r, left, right, stats):
    m = p // 2
    multi = [
        (0,) + J
        for k in range(2, m // 2 + 1)
        for J in combinations(range(2, m + 1), k)
        if all(J[i] - J[i - 1] > 1 for i in range(1, len(J)))
    ]
    for (u, v), U in left.items():
        for (s, t), V in right.items():
            a, b = r * v - p * t, p * s - r * u
            if not a or not b or a == b:
                continue
            h = gcd(a, b)
            a //= h
            b //= h
            # The uncentered lag zero is also an integer multiple of 1/g.
            D = r * (u * a * a + v * b * b) - p * (s * a * a + t * b * b)
            if D % (p * r // gcd(p, r)):
                continue

            def table(rows, co, a=a, b=b):
                for w, lag in rows:
                    yield (
                        tuple(
                            co * (x * a * a + y * a * b + z * b * b) for x, y, z in lag
                        ),
                        w,
                    )

            d = defaultdict(list)
            for h, z in table(V, p):
                d[h].append(z)
            for h, w in table(U, r):
                for z in d.get(h, ()):
                    stats["lag"] += 1
                    x, y = (
                        tuple((0, a, b)[i] for i in w),
                        tuple((0, a, b)[i] for i in z),
                    )
                    if any(r * monomial(x, J) != p * monomial(y, J) for J in multi):
                        continue
                    stats["all"] += 1
                    if (w + z) > tuple(0 if not i else 3 - i for i in w + z):
                        continue
                    yield w, z, x, y, D


CASES = [(16, 10), (16, 12), (16, 14), (16, 15), (18, 12), (18, 14), (18, 15), (18, 16)]

HERE = Path(__file__).resolve().parent
CHECKS = HERE / "checks"


def template_period(x, y):
    """Find a common background with one exceptional site on each circle."""
    p, r = len(x), len(y)
    g = gcd(p, r)
    for i in range(g):
        pieces = [x[k::g] for k in range(g)]
        if any(k != i and len(set(a)) > 1 for k, a in enumerate(pieces)):
            continue
        for j in range(i, p, g):
            t = x[j:] + x[:j]
            block = t[g : g * 2]
            if t[0] == block[0] or t[1:] != (block * (p // g))[1:]:
                continue
            for k in range(r):
                w = y[k:] + y[:k]
                if w[1:] == (block * (r // g))[1:] and r * (t[0] - block[0]) == p * (
                    w[0] - block[0]
                ):
                    h = next(
                        t for t in range(1, g + 1) if block[t:] + block[:t] == block
                    )
                    return h
    return None


def generate(p, r):
    left, right = grouped(p, p // 2), grouped(r, p // 2)
    stats = Counter()
    total = 0
    data = []
    for w, z, x, y, D in match(p, r, left, right, stats):
        if D <= 0:
            raise ArithmeticError("Unexpected nonpositive X variance")
        h = template_period(x, y)
        if h is None:
            raise ArithmeticError("No single-defect description")
        stats[p // h] += 1
        v = merge(x, y)
        k = max(v) + 1
        total += (3**k - 3 * 2**k + 3) // 6
        it = iter(v)
        template = tuple(-i if i else next(it) for i in w + z)
        data.append(" ".join(map(str, (k,) + template)) + "\n")
    print(
        "projection",
        p,
        r,
        "lag",
        stats["lag"],
        "all",
        stats["all"],
        "after swap",
        len(data),
        "by p/t",
        sorted((k, v) for k, v in stats.items() if isinstance(k, int)),
        flush=True,
    )
    return "".join(data).encode("ascii"), total


def audit_partition(p, r, data, keep):
    reasons = Counter()
    for row in data.decode("ascii").splitlines():
        a, b = row.split()
        if len(a) != p or len(b) != r or set(a + b) != set("01234"):
            raise ValueError("Invalid partition")
        x, y = tuple(map(int, a)), tuple(map(int, b))
        reason = exclude(x, y)
        if not reason:
            raise ValueError("Unresolved partition", x, y)
        reasons[reason] += 1
    if sum(reasons.values()) != keep:
        raise ValueError("Unexpected partition count")
    return reasons


def slow_check(p, r, data, expected):
    # Independent of both C++ rejections, replay the previous Python plane test.
    reasons = Counter()
    for row in data.decode("ascii").splitlines():
        n, *template = map(int, row.split())
        for parts in assignments(n):
            names = parts + (3, 4)
            word = tuple(names[k] for k in template)
            x, y = word[:p], word[p:]
            if sum(r * x.count(i) != p * y.count(i) for i in range(5)) < 4:
                reasons["support"] += 1
                continue
            reason = exclude(x, y)
            if not reason:
                raise ArithmeticError("Unresolved partition", x, y)
            reasons[reason] += 1
    if sum(reasons.values()) != expected:
        raise ArithmeticError(p, r, expected)
    print("all partitions in Python", p, r, dict(sorted(reasons.items())), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rebuild", action="store_true")
    ap.add_argument("--jobs", type=int, default=4, choices=range(1, 11))
    ap.add_argument("--all-partitions", action="store_true")
    opts = ap.parse_args()
    rows = [
        tuple(map(int, row.split()))
        for row in (CHECKS / "extension.tsv").read_text().splitlines()
    ]
    if [row[:2] for row in rows] != CASES:
        raise ValueError("Case list mismatch")
    with TemporaryDirectory() as td:
        wd = Path(td)
        if opts.rebuild:
            for name in ("screen", "partitions"):
                subprocess.run(
                    [
                        os.environ.get("CXX", "clang++"),
                        "-std=c++17",
                        "-O3",
                        "-pthread",
                        str(HERE / (name + ".cpp")),
                        "-o",
                        str(wd / name),
                    ],
                    check=True,
                )
        for p, r, count, keep, part, passed in rows:
            independent = sum(
                representative_count(p, 1, k, True, True)
                * representative_count(r, k, 5, False, True)
                for k in (3, 4, 5)
            )
            if independent != count:
                raise ArithmeticError("Star count", p, r, count, independent)
            input_data, total = generate(p, r)
            if total != part:
                raise ArithmeticError("Partition count", p, r, total, part)
            if opts.all_partitions:
                slow_check(p, r, input_data, part)
            stars = gzip.decompress((CHECKS / f"{p}-{r}.tsv.gz").read_bytes())
            isolated = gzip.decompress((CHECKS / f"prj{p}-{r}.tsv.gz").read_bytes())
            if opts.rebuild:
                dest = wd / "out.tsv"
                result = subprocess.check_output(
                    [str(wd / "screen"), str(p), str(r), str(dest), str(opts.jobs)]
                )
                if (
                    list(map(int, result.split())) != [p, r, count, keep]
                    or dest.read_bytes() != stars
                ):
                    raise ArithmeticError("Star file mismatch", p, r)
                result = subprocess.run(
                    [str(wd / "partitions"), str(p), str(r)],
                    input=input_data,
                    capture_output=True,
                    check=True,
                )
                if (
                    list(map(int, result.stderr.split())) != [p, r, part, passed]
                    or result.stdout != isolated
                ):
                    raise ArithmeticError("Partition file mismatch", p, r)
            for kind, number, audit in [
                ("star", count, audit_pair(p, r, stars, keep)),
                ("partition", part, audit_partition(p, r, isolated, passed)),
            ]:
                print(kind, p, r, number, dict(sorted(audit.items())), flush=True)
        print(
            "PASS. Totals for stars, retained stars, partitions, retained partitions",
            *(sum(v) for v in list(zip(*rows))[2:]),
            "zero unresolved.",
        )
        print(
            "Both C++ screens reproduced." if opts.rebuild else "Read saved survivors."
        )


if __name__ == "__main__":
    main()
