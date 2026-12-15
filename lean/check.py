"""Build the proofs, check axiom dependencies and replay each proof module."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "ForwardDissipation"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory with the pinned lean and lake binaries")
    parser.add_argument("--fetch", action="store_true", help="fetch imported Mathlib modules and their dependencies")
    args = parser.parse_args()

    env = os.environ.copy()
    if args.lean_bin:
        bindir = args.lean_bin.resolve(strict=True)
        env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env.get("PATH"))
    if not lake:
        raise SystemExit("Lake not found. Install Lean or supply --lean-bin.")
    env.setdefault("LEAN_NUM_THREADS", "4")
    env.setdefault("MATHLIB_CACHE_DIR", str(ROOT / ".lake" / "mathlib-cache"))

    def run(*tokens: str, quiet: bool = False) -> str:
        # Use the project's cwd so that elan honors lean-toolchain.
        cmd = [lake, *tokens]
        result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE if quiet else None,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        if result.returncode:
            if result.stdout:
                print(result.stdout)
            raise SystemExit(f"{' '.join(tokens)} failed (exit {result.returncode})")
        return result.stdout or ""

    sources = sorted(PROOFS.glob("*.lean"))
    modules = ["ForwardDissipation." + p.stem for p in sources]
    umbrella = (ROOT / "ForwardDissipation.lean").read_text(encoding="utf-8")
    imported = re.findall(r"^public import (ForwardDissipation\.[.\w]+)$", umbrella, re.M)
    if not modules or sorted(imported) != modules:
        raise SystemExit("The library entry point must import every proof module exactly once.")
    text = "\n".join(p.read_text(encoding="utf-8") for p in sources)
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", text):
        raise SystemExit("Disallowed proof shortcut or local axiom in the development.")
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if args.fetch:
        deps = sorted(set(re.findall(r"^(?:public )?import (Mathlib\.[.\w]+)$", text, re.M)))
        if not deps:
            raise SystemExit("No Mathlib imports found.")
        run("exe", "cache", "get", *deps)
    actual = run("env", "lean", "--version", quiet=True)
    if f"version {version}," not in actual:
        raise SystemExit(f"Expected Lean {version}. Got {actual.strip()}")
    print(f"Lean {version}", flush=True)
    run("--wfail", "build", quiet=True)
    print("Build passed with warnings treated as errors.", flush=True)
    audit = run("env", "lean", "Audit.lean", quiet=True)
    if f"in {len(modules)} proof modules." not in audit:
        raise SystemExit("Not every proof module was audited.\n" + audit)
    print(audit.strip(), flush=True)
    # On Windows, replaying several large environments in the same process
    # can crash the checker. Use a fresh process for each individual module.
    env["LEAN_NUM_THREADS"] = "1"
    for module in modules:
        result = run("env", "leanchecker", "-v", module, quiet=True)
        if f"replaying {module}" not in result:
            raise SystemExit(f"Missing replay confirmation for {module}.\n{result}")
        print(f"Kernel replay passed for {module}.", flush=True)
    public = len(re.findall(r"^theorem ", text, re.M))
    private = len(re.findall(r"^private theorem ", text, re.M))
    print(f"Checked {public} public theorems and {private} private lemmas in {len(modules)} modules.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
