"""Check identities displayed in the review draft and compare with saved data.

Run from the repository root with python -B verify_revision.py.
All algebraic equalities below use exact arithmetic. No theorem is certified.
"""
import csv
import re
from pathlib import Path
import sympy as s

ROOT=Path(__file__).resolve().parent


def zero(expr):
    z=s.factor(s.together(expr))
    if z!=0: raise AssertionError(z)


def check_polynomials():
    mu,v,z,B,a,d,e,x,P,D,Y,rho,phi=s.symbols("mu v z B alpha d e x P D Y rho phi")
    # Section 2: odd block and determinant of the even block.
    odd=B*v/2-mu**2
    even=s.Matrix([[B*mu,odd],[odd,B*z/6-mu*v]])
    zero(even.det()-(B**2*(2*mu*z-3*v**2)/12-mu**4))
    # Section 8: linearized vanishing jet substituted into the quadratic.
    X=-D*Y*phi
    zero((rho*X**2+P*X*Y+D**2*Y**2)-D*Y**2*(rho*D*phi**2-P*phi+D))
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
    print("Exact identities passed for Sections 2, 8, 19, 21 and the one-bit inversion.")


def check_tables():
    with (ROOT/"data"/"figure2a_summary.csv").open(encoding="utf-8") as fp:
        rows={int(row[0]):row[1:] for row in list(csv.reader(fp))[1:]}
    for turns,expected in [(10000,[.48,1.07,2.70,1.49,4.00]),
                           (100000,[1.90,2.33,3.15,2.62,5.13])]:
        assert [round(float(x),2) for x in rows[turns][:5]]==expected
    assert min(n for n in rows if float(rows[n][4])>4.8)==32768
    assert int(rows[32768][-1])==188
    with (ROOT/"data"/"figure2b_summary.csv").open(encoding="utf-8") as fp:
        pilot=list(csv.reader(fp))[-1]
    assert pilot[0]=="pilot" and round(float(pilot[3]),2)==5.41 and int(pilot[-1])==251
    print("Section 20 table, grid crossing and pilot summaries agree with the supplied CSVs.")


def check_source():
    text=(ROOT/"paper.tex").read_text(encoding="utf-8")
    labels=re.findall(r"\\label\{([^}]+)\}",text)
    refs=re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",text)
    assert len(labels)==len(set(labels))==51 and not (set(refs)-set(labels))
    assert len(re.findall(r"\\bibitem\{",text))==23
    assert len(re.findall(r"\\includegraphics\[",text))==2
    assert re.findall(r"\\sect\{([^}]+)\}",text)==[str(i) for i in range(1,22)]+["A"]
    print("All 21 section numbers, Appendix A, 51 equation labels, two figures and 23 references present.")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without optimization.")
    check_source()
    check_polynomials()
    check_tables()
