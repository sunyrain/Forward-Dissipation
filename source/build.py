"""Build the paper from source/main.tex without overwriting the archived PDF."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parent
ENGINE = "pdflatex"
STEM = "Forward-Dissipation"


def main():
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target) as work:
        cmd = [ENGINE, "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", "-output-directory=" + work, "-jobname=" + STEM, "main.tex"]
        for _ in range(3):
            subprocess.run(cmd, cwd=SOURCE, check=True)
        log = (Path(work) / (STEM + ".log")).read_text(encoding="utf-8", errors="replace")
        if re.search(r"Overfull|Missing character|There were undefined references|multiply defined|Label\(s\) may have changed", log):
            raise SystemExit("Check the final TeX pass for overflow, missing glyphs or references.")
        result = Path(work) / (STEM + ".pdf")
        shutil.copy2(result, target / result.name)
    print("Built", target / result.name)


if __name__ == "__main__":
    main()
