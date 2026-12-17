"""Regenerate the experiment tables from scratch and compare with the archive."""
import csv
from math import isclose, isfinite
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COMMANDS = ["measurements.py", "double_dot.py", "check_bounds.py"]
TABLES = ["bounds.csv", "controls.csv", "reference.csv", "rounding.csv", "streams.csv", "traces.csv", "turns.csv"]


def compare(reference, generated):
    if reference == generated:
        return True
    try:
        a, b = float(reference), float(generated)
    except ValueError:
        return False
    return isfinite(a) and isfinite(b) and isclose(a, b, rel_tol=1e-9, abs_tol=1e-11)


def check_table(path):
    with (HERE/path.name).open(encoding="utf-8", newline="") as a, \
            path.open(encoding="utf-8", newline="") as b:
        rows = 0
        for rows, (ref, out) in enumerate(zip(csv.reader(a), csv.reader(b), strict=True), 1):
            for col, (expected, observed) in enumerate(zip(ref, out, strict=True), 1):
                if not compare(expected, observed):
                    raise ValueError(f"{path.name} row {rows} column {col} "
                                     f"expected {expected!r}, observed {observed!r}")
        if rows < 2:
            raise ValueError(f"Missing observations in {path.name}")
    print(f"PASS  {path.name}  {rows - 1} rows")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    with TemporaryDirectory(prefix="replay-") as tmp:
        work = Path(tmp)/"experiments"
        work.mkdir()
        for f in HERE.glob("*.py"):
            if f.name != "replay.py":
                shutil.copy2(f, work/f.name)
        shutil.copy2(HERE/"observations.npz", work/"observations.npz")
        shutil.copytree(HERE.parent/"calculations", Path(tmp)/"calculations",
                        ignore=shutil.ignore_patterns("__pycache__"))
        env = dict(os.environ, NUMBA_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
                   OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1",
                   MPLBACKEND="Agg", MPLCONFIGDIR=str(Path(tmp)/"mplconfig"))
        for cmd in COMMANDS:
            print(f"Running {cmd}", flush=True)
            subprocess.run([sys.executable, "-B", *cmd.split()], env=env, cwd=work, check=True)
        if sorted(p.name for p in work.glob("*.csv")) != sorted(TABLES):
            raise ValueError("Different set of experiment tables")
        for name in TABLES:
            check_table(work/name)
    print("All experiment tables agree within relative 1e-9 and absolute 1e-11 tolerances.")


if __name__ == "__main__":
    main()
