"""Count the aligned comparisons and test the isolated projections at 20."""

import argparse
import os
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from extension import grouped, match, template_period

HERE = Path(__file__).resolve().parent


def partitions(n):
    return (3**n - 3 * 2**n + 3) // 6


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rebuild", action="store_true")
    args = ap.parse_args()
    expected = "".join(
        f"{p} {r} {partitions(r)} 0 {partitions(r - 1)} 0\n"
        for p in range(5, 21)
        for r in range(p // 2 + 2, p)
    ).encode("ascii")
    if (HERE / "checks/aligned.txt").read_bytes() != expected:
        raise ArithmeticError("Unexpected aligned counts")
    if args.rebuild:
        with TemporaryDirectory() as td:
            exe = Path(td) / "aligned"
            subprocess.run(
                [
                    os.environ.get("CXX", "clang++"),
                    "-std=c++17",
                    "-O3",
                    str(HERE / "aligned.cpp"),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            if subprocess.check_output([str(exe)]) != expected:
                raise ArithmeticError("Aligned scan mismatch")
    print("Aligned counts", len(expected.splitlines()), "pairs, rebuilt", args.rebuild)
    left = grouped(20, 10)
    for r, count in [(12, 12), (14, 4), (15, 18), (16, 12), (18, 4)]:
        stats = Counter()
        lengths = Counter()
        for _, _, x, y, _ in match(20, r, left, grouped(r, 10), stats):
            h = template_period(x, y)
            if h is None:
                raise ArithmeticError("No common template", x, y)
            lengths[20 // h] += 1
        if sum(lengths.values()) != count:
            raise ArithmeticError("Unexpected number of projections", r)
        print(20, r, "per compressed length", sorted(lengths.items()))


if __name__ == "__main__":
    main()
