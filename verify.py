"""Check the archived files and optionally run the calculations and Lean proofs."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in seen or not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit(f"Invalid or missing path: {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        seen.add(path)
    for name in ("Forward-Dissipation.pdf", "source/main.tex", "README.md", "CITATION.cff",
                 "lean/lean-toolchain", "lean/checks.txt", "verify.py",
                 "research/check_networks.py",
                 "research/Forward-Turns.pdf",
                 "research/Forward-Turns.tex",
                 "research/Fixed-Queries.pdf",
                 "research/Fixed-Queries.tex",
                 "research/check_fixed.py",
                 "research/FixedQueries.lean",
                 "research/Landing-Phases.pdf",
                 "research/Landing-Phases.tex",
                 "research/check_phases.py",
                 "research/LandingPhases.lean",
                 "research/README.md",
                 "experiments/requirements.txt",
                 "experiments/README.md",
                 "experiments/replay.py",
                 "experiments/observations.npz",
                 "lean/ForwardDissipation/Networks.lean",
                 "supplement/Forward-Dissipation-Companion.tex",
                 "supplement/Forward-Dissipation-Companion.pdf",
                 ):
        if ROOT / name not in seen:
            raise SystemExit(f"Missing manifest entry: {name}")
    print(f"Verified {len(seen)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun the numerical or symbolic checks")
    parser.add_argument("--lean", action="store_true", help="check formal proofs using the pinned toolchain")
    parser.add_argument("--experiments", action="store_true", help="regenerate the exploratory tables in temporary storage")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Please enable Python assertions.")
    check_files()
    python = [sys.executable, "-B"]
    if args.full:
        subprocess.run([*python, "checks/reproduce.py", "--full"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_networks.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_phases.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_fixed.py"], cwd=ROOT, check=True)
    if args.experiments:
        subprocess.run([*python, "experiments/replay.py"], cwd=ROOT, check=True)
    if args.lean:
        subprocess.run([*python, "check.py"], cwd=ROOT / "lean", check=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "../research/LandingPhases.lean"], cwd=ROOT / "lean", check=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "../research/FixedQueries.lean"], cwd=ROOT / "lean", check=True)


if __name__ == "__main__":
    main()
