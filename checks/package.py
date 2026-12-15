"""Refresh SHA256SUMS.txt and package tracked project files. Run from a clean checkout."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "SHA256SUMS.txt"
PROJECT = "Forward-Dissipation"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest-only", action="store_true")
    args = parser.parse_args()
    if (ROOT / ".git").exists():
        output = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        names = set(output.decode("utf-8").rstrip("\0").split("\0"))
    else:
        names = {line.split("  ", 1)[1] for line in MANIFEST.read_text(encoding="utf-8").splitlines()}
    names.discard(MANIFEST.name)
    if not {PROJECT + ".pdf", "lean/checks.txt", "source/main.tex", "verify.py"} <= names:
        raise SystemExit("The project inventory is incomplete.")
    rows = []
    for name in sorted(names):
        path = (ROOT / name).resolve()
        if (not path.is_relative_to(ROOT) or not path.is_file()
                or {".git", ".lake", ".venv", "Zenodo", "build", "__pycache__"} & set(Path(name).parts)):
            raise SystemExit(f"Invalid archive entry: {name}")
        rows.append(sha256(path.read_bytes()).hexdigest() + "  " + name + "\n")
    MANIFEST.write_bytes("".join(rows).encode("utf-8"))
    print("Updated", MANIFEST.name, "for", len(names), "files")
    if args.manifest_only:
        return
    out = ROOT / "build" / (PROJECT + ".zip")
    out.parent.mkdir(exist_ok=True)
    with ZipFile(out, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for name in sorted(names | {MANIFEST.name}):
            archive.write(ROOT / name, PROJECT + "/" + name)
    with ZipFile(out) as archive:
        if archive.testzip() is not None:
            raise SystemExit("ZIP integrity check failed.")
    print("Created", out)


if __name__ == "__main__":
    main()
