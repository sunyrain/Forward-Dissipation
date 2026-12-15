"""Check identities in the manuscript and compare with saved data.

Run from the repository root with python -B checks/reproduce.py. Add --full
to rerun the study and companion examples in a temporary directory.
All algebraic equalities below use exact arithmetic. No theorem is certified.
"""
import argparse
import csv
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from math import isclose, isfinite
from pathlib import Path
from statistics import median, quantiles
import sympy as s

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from calculations.certify import bounds, coeffs, exact_clock

ROOT=Path(__file__).resolve().parent.parent


def zero(expr):
    z=s.factor(s.together(expr))
    if z!=0: raise AssertionError(z)


def check_reference_motors():
    """Check the opening example independently of the printed decimals."""
    mu,half_var=coeffs(2)
    var=2*half_var
    assert (mu,var)==(F(3,8),F(15,256))
    # coth(A0/6) = coth(log 3) and tanh(A0/12) = tanh((log 3)/2).
    assert 3*var/mu**2==F(9+1,9-1)==F(5,4)
    assert 4*mu/3==F(3-1,3+1)==F(1,2)

    # A0 = 12 atanh(1/2). Enclose the omitted terms by a geometric sum.
    n=40
    low=12*sum(F(1,2**k*k) for k in range(1,2*n,2))
    high=low+F(16,2**(2*n+1)*(2*n+1))
    lo8,hi8=bounds(8)
    assert 0<low-hi8<=high-lo8<F(3,10**6)
    for lo,hi,rounded in [(low,high,6591674),(lo8,hi8,6591671)]:
        assert round(lo*10**6)==round(hi*10**6)==rounded

    # Extract jump-count and waiting-time moments from their transforms.
    # The count generating function below uses the root equal to 1 at z=1.
    z,t=s.symbols('z t')
    motors=[(9,1,0,1,F(15,4),F(1,10),27),
            (F(2349,272),F(29,272),F(144,493),F(128,29),F(123,40),F(5,41),729)]
    for u,w,b,h,k0,w0,critical in motors:
        u,w,b,h=map(s.Rational,(u,w,b,h))
        c=u+w
        K=((c-s.sqrt(c**2-4*u*w*z**2))/(2*w*z))**3
        D=c+t+b*t/(t+h)
        W=c/D
        mK=K.diff(z).subs(z,1)
        vK=K.diff(z,2).subs(z,1)+mK-mK**2
        mW=-W.diff(t).subs(t,0)
        vW=W.diff(t,2).subs(t,0)-mW**2
        zero(mK-k0)
        zero(mW-w0)
        zero(mK*mW-mu)
        zero(mK*vW+vK*mW**2-var)
        # D is increasing up to the edge. Only the second model has a pole.
        assert b==0 or h>4
        zero(s.cancel(D).subs(t,-4)-2*s.sqrt(u*w))
        zero((u/w)**3-critical**2)

    print("Three-site example: 8-moment gap < 3e-6, exact length bound, "
          "equal means and variances, edge 4, critical moments 27 and 729.")


def check_matching_polynomial():
    """Test the Section 14 zero count on two actual higher-cost models."""
    x=s.Symbol("x")
    rho=s.Rational(1,729)
    P=((10+x)**3-27*(10+x))/729  # bare length-three model, D=1

    def to_poly(coeffs_at_minus_x):
        return sum(v*(-x)**i for i,v in enumerate(coeffs_at_minus_x))

    for leaves in (1,4):
        U,D=exact_clock(leaves)
        # The doubled-cost model has exp(-B)=rho**2. Apply T_3(z)=4z^3-3z
        # to H(x) cosh(B/6) with cosh(B/6)=41/9 to form its rational pair.
        c=s.Rational(41,9)*to_poly(U)
        den=to_poly(D)
        P1=2*rho*(4*c**3-3*c*den**2)
        D1=den**3
        assert s.gcd(P1,D1)==1
        X=P1-P*D1
        Y=(rho-rho**2)*D1
        poly=s.Poly(rho*X**2+P*X*Y+Y**2,x)
        order=min(i for (i,) in poly.monoms())
        assert not poly.is_zero and order==2*leaves+1
        assert order<=poly.degree()<=2*(3+s.degree(D1,x))
        print(f"{2*leaves} moments matched: polynomial vanishes to order "
              f"{order} at zero, degree {poly.degree()}.")


def check_polynomials():
    mu,v,z,B,a,d,e,x,P,D,Y,rho,phi=s.symbols("mu v z B alpha d e x P D Y rho phi")
    # Section 2: odd block and determinant of the even block.
    odd=B*v/2-mu**2
    even=s.Matrix([[B*mu,odd],[odd,B*z/6-mu*v]])
    zero(even.det()-(B**2*(2*mu*z-3*v**2)/12-mu**4))
    # Section 8: linearized vanishing jet substituted into the quadratic.
    X=-D*Y*phi
    zero((rho*X**2+P*X*Y+D**2*Y**2)-D*Y**2*(rho*D*phi**2-P*phi+D))
    # Sections 8 and 14: let both denominators vary independently.
    Db,rb,pb=s.symbols("D_bar rho_bar phi_bar")
    X=Db*(1/pb+rb*pb)*D-D*(1/phi+rho*phi)*Db
    Y=(rho-rb)*Db
    zero(X+D*Y*phi-D*Db*(phi-pb)*(1/(phi*pb)-rb))
    # Section 10: the moving pole contributes a double pole after scaling.
    c=s.Symbol("c")
    scale=1/(1-a)
    term=c*x/(1+scale*x)
    zero(s.diff(term,a)/(c*s.diff(scale,a))+x**2/(1+scale*x)**2)
    # Section 19: positivity of the determinant at three count coefficients.
    T=(d-e)/d**2-1/a
    block=s.Matrix([[a*(B+a),(B+2*a)*d],
                    [(B+2*a)*d,(B+2*a)*(d-e)+d**2]])
    zero(block.det()-d**2*(a*(B+a)*(B+2*a)*T-a**2))
    u=x*d
    prob2=x*(e+d**2/2)
    w=x-u+3*prob2
    zero((s.Rational(1,2)+x/(3*(w-x))-1/a)-T
         -x*(2*u-3*prob2)**2/(3*u**2*(w-x)))
    # Section 21: set x=tanh(B/(4N)). The threshold is x >= lambda*mu/N.
    h=(1-x**2)/(1+x**2)
    bias=2*x/(1+x**2)
    zero((1-h)/bias-x)
    # One-bit calibration identity with R=1/phi+rho*phi and p=1-phi.
    p=1-phi
    zero(1/phi+rho*phi-(1+rho)-p*((1-rho)+p/(1-p)))
    print("Exact identities passed for Sections 2, 8, 10, 14, 19, 21 and the one-bit inversion.")


def table(name):
    with (ROOT / "calculations/data" / f"{name}.csv").open(newline="", encoding="utf-8") as fp:
        return list(csv.DictReader(fp))


def compare(row, key, value):
    if not isclose(float(row[key]), value, rel_tol=0, abs_tol=1e-12):
        raise AssertionError((row, key, value))


def check_tables():
    # Recompute every summary from the stored streams, independently of NumPy.
    methods = ("count_H", "count_KL", "count_contrast", "time_KL", "time_joint")
    grid = sorted({round(2**(j/2)) for j in range(18, 37)} | {1000, 10000, 100000})
    runs = table("figure2a_streams")
    assert [(int(r["stream"]), int(r["turns"])) for r in runs] == [
        (i, n) for i in range(1, 257) for n in grid]
    summary = table("figure2a_summary")
    assert [int(r["turns"]) for r in summary] == grid
    rows = {}
    for j, row in enumerate(summary):
        sample = runs[j::len(grid)]
        for method in methods:
            values = [float(r[method]) for r in sample]
            assert all(isfinite(x) and x >= 0 for x in values)
            compare(row, "median_" + method, median(values))
        joint = [float(r["time_joint"]) for r in sample]
        deciles = quantiles(joint, n=10, method="inclusive")
        compare(row, "time_joint_p10", deciles[0])
        compare(row, "time_joint_p90", deciles[-1])
        assert int(row["time_joint_above_4_8"]) == sum(x > 4.8 for x in joint)
        rows[grid[j]] = [float(row["median_" + key]) for key in methods]
    for turns,expected in [(10000,[.48,1.07,2.70,1.49,4.00]),
                           (100000,[1.90,2.33,3.15,2.62,5.13])]:
        assert [round(x, 2) for x in rows[turns]] == expected
    assert min(n for n in grid if rows[n][4] > 4.8) == 32768
    assert int(summary[grid.index(32768)]["time_joint_above_4_8"]) == 188
    assert all(max(rows[n][:4]) <= 4.8 for n in grid)

    runs = table("figure2b_streams")
    assert [int(r["stream"]) for r in runs] == list(range(1, 257))
    summary = table("figure2b_summary")
    rates = ["1.0", "2.0", "3.0", "3.5", "4.0", "4.5", "5.0", "6.0", "8.0", "pilot"]
    assert [r["rate"] for r in summary] == rates
    for row in summary:
        rate = row["rate"]
        assert int(row["turns_for_inference"]) == (99488 if rate == "pilot" else 100000)
        limits = [float(r["rate_" + rate]) for r in runs]
        assert all(isfinite(x) and x >= 0 for x in limits)
        deciles = quantiles(limits, n=10, method="inclusive")
        compare(row, "p10", deciles[0])
        compare(row, "median", median(limits))
        compare(row, "p90", deciles[-1])
        assert int(row["above_4_8"]) == sum(x > 4.8 for x in limits)
    pilot = summary[-1]
    assert round(float(pilot["median"]), 2) == 5.41 and int(pilot["above_4_8"]) == 251
    print("Section 20: all 22 grid points and 10 rate summaries agree with the individual streams.")


def check_source():
    text=(ROOT/"source/main.tex").read_text(encoding="utf-8")
    labels=re.findall(r"\\label\{(?!part:)([^}]+)\}",text)
    parts=re.findall(r"\\partentry\{([IV]+)\}",text)
    assert parts==["I","II","III","IV","V","VI","VII"]
    refs=re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",text)
    assert len(labels)==len(set(labels))==51 and not (set(refs)-set(labels))
    assert len(re.findall(r"\\bibitem\{",text))==23
    assert len(re.findall(r"\\includegraphics\[",text))==2
    assert re.findall(r"\\sect\{([^}]+)\}",text)==[str(i) for i in range(1,22)]+["A"]
    print("All 21 section numbers, Appendix A, 51 equation labels, two figures and 23 references present.")


def compare_csv(saved, generated):
    """Require the same rows and labels, allowing platform roundoff in numbers."""
    with saved.open(encoding="utf-8", newline="") as a, generated.open(encoding="utf-8", newline="") as b:
        for line, (left, right) in enumerate(zip(csv.reader(a), csv.reader(b), strict=True), 1):
            for col, (x, y) in enumerate(zip(left, right, strict=True), 1):
                if x == y:
                    continue
                try:
                    if isclose(float(x), float(y), rel_tol=1e-10, abs_tol=1e-12):
                        continue
                except ValueError:
                    pass
                raise AssertionError(f"{saved.name} row {line}, column {col}: {x!r} vs {y!r}")


def reproduce():
    """Generate all outputs away from the archived reference files."""
    with tempfile.TemporaryDirectory(prefix="forward-dissipation-") as tmp:
        work = Path(tmp)
        (work / "source").mkdir()
        shutil.copyfile(ROOT / "source/main.tex", work / "source/main.tex")
        (work / "source/figures").mkdir()
        for directory in ("calculations", "calculations/data", "supplement"):
            target = work / directory
            target.mkdir()
            for source in (ROOT / directory).glob("*.py"):
                shutil.copyfile(source, target / source.name)
        for command in [
            ["calculations/eight_moments.py"],
            ["calculations/reproduce.py"],
            ["calculations/data/export_tables.py"],
            ["supplement/check_extensions.py", "--csv"],
            ["supplement/one_bit_demo.py", "--csv"],
            ["supplement/linear_inference.py"],
        ]:
            print("Running", *command, flush=True)
            subprocess.run([sys.executable, "-B", *command], check=True, cwd=work)
        for figure in ("cost.pdf", "sampling.pdf"):
            assert (work / "source/figures" / figure).read_bytes().startswith(b"%PDF-")
        files = [Path("calculations/data") / f"figure2{panel}_{kind}.csv"
                 for panel in ("a", "b") for kind in ("streams", "summary")]
        files += [Path("supplement") / name for name in ("one_bit_risk.csv", "stall_information.csv")]
        for path in files:
            compare_csv(ROOT / path, work / path)
            print("Verified", path)
        print("Both figures regenerated. All six CSV files match within numerical tolerance.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also reproduce all six CSV files in temporary storage")
    args = parser.parse_args()
    if not __debug__: raise RuntimeError("Run without optimization.")
    check_source()
    check_reference_motors()
    check_matching_polynomial()
    check_polynomials()
    check_tables()
    if args.full:
        reproduce()
