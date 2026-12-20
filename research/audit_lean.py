"""Compile standalone proof supplements and check their explicit axiom reports."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(source, output, filename):
    """Public theorems use the file stem as namespace in these supplements."""
    declarations = re.findall(r"^(?:theorem|lemma)\s+(\S+)", source, re.M)
    expected = {f"{filename.stem}.{name}" for name in declarations}
    if not declarations or len(expected) != len(declarations):
        raise ValueError(f"Missing or duplicate public declarations in {filename}")
    found = set()
    for name, dependencies in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            output):
        unexpected = set(filter(None, re.split(r"[,\s]+", dependencies))) - ALLOWED
        if unexpected or name in found:
            raise ValueError(f"Review axiom report for {name}. Unexpected dependencies {unexpected}")
        found.add(name)
    if found != expected:
        raise ValueError(f"Report mismatch for {filename} at {sorted(found ^ expected)}")
    return len(found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch the relevant Mathlib cache")
    args = parser.parse_args()
    entries = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    files = [Path(line.split("  ", 1)[1]) for line in entries]
    sources = {f: (ROOT / f).read_text(encoding="utf-8") for f in files
               if f.parent == Path("research") and f.suffix == ".lean"}
    if not sources:
        raise SystemExit("No Lean supplements in the manifest.")
    disk = {path.relative_to(ROOT) for path in (ROOT / "research").glob("*.lean")}
    if set(sources) != disk:
        raise SystemExit(f"Missing or unlisted Lean files: {sorted(set(sources) ^ disk)}")
    if args.fetch:
        modules = sorted(set(re.findall(r"^import (Mathlib\.[.\w]+)$",
                                        "\n".join(sources.values()), re.M)))
        subprocess.run(["lake", "exe", "cache", "get", *modules], cwd=ROOT / "lean", check=True)
    total = 0
    for path, source in sources.items():
        result = subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", str(Path("..") / path)],
                                cwd=ROOT / "lean", text=True, encoding="utf-8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        total += check_reports(source, result.stdout, path)
    print(f"Checked {total} axiom reports across {len(sources)} standalone proof supplements.")


if __name__ == "__main__":
    main()
