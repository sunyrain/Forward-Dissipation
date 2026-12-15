"""Run all reproduced calculations. Enable Python assertions."""
from pathlib import Path
import sys
import subprocess

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    d=Path(__file__).resolve().parent
    for item in ("budget.py","certify.py","verify.py","clocks.py","confidence.py","verify_extensions.py","fluctuations.py","count_certificate.py","figure.py","sampling.py"):
        print("==",item,"==",flush=True)
        subprocess.run([sys.executable, "-B", str(d / item)],cwd=d,check=True)
