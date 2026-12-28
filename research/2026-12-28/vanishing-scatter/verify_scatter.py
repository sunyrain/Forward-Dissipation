"""Exact algebra and finite rate checks for Vanishing-Scatter.tex.

Python 3.10+, SymPy. No files or random samples are read.
"""

from fractions import Fraction as F
from itertools import product
import sympy as sp


def zero(expr):
    assert sp.cancel(expr) == 0, expr


def algebra():
    x, rho, d, q, z = sp.symbols("x rho d q z")
    # Finite-difference derivatives and the Fourier/Laplace polynomial symbol.
    def f(j):
        return sp.log(1 + j*x)

    zero(sp.diff(2*f(1)-f(2), x) - 2*x/((1+x)*(1+2*x)))
    zero(sp.diff(f(3)-3*f(2)+3*f(1), x)
         - 6*x*x/((1+x)*(1+2*x)*(1+3*x)))
    zero((-d+z*rho*d*d)*(1+rho*d)+d
         - (z-1)*rho*d*d-z*rho**2*d**3)
    # Independent check on the differentiated Gaussian itself.
    var = q*q+z*rho*rho
    K = sp.exp(-(x-rho)**2/(2*var))/sp.sqrt(var)
    zero((sp.diff(K,rho)+sp.diff(K,x)-z*rho*sp.diff(K,x,2))/K)
    p, h, m, u, v, j = sp.symbols("p h m u v j")
    one = sp.ones(2,1)
    a = sp.Matrix([[p,1-p]])
    I = sp.eye(2)
    Pi = one*a
    K0 = Pi+m*(I-Pi)
    # h=1-r*tau, m=mu.
    P = (1-h)*K0*(I-h*K0).inv()
    gamma = (1-h)*m/(1-h*m)
    assert (P-Pi-gamma*(I-Pi)).applyfunc(sp.cancel).is_zero_matrix
    W = sp.Matrix([[u, v],[j, d]])
    prod = (a*W*Pi*W*one)[0]
    zero(prod-(a*W*one)[0]**2)
    # Entrance-aligned coordinates at T=0, keeping the displayed leading terms.
    c, l, b, C, chi = sp.symbols("c l b C chi")
    d0 = m*x/(1+c*m*m)
    U = sp.Matrix([[-d0,-m*l-m*m*c*C],[C,d0]])
    aa, ee = sp.Matrix([[1,0]]), sp.Matrix([1,b])
    val = (aa*U*(I-ee*aa)*U*ee)[0]
    zero(val.subs(m,0))
    zero(val.diff(m).subs(m,0)+l*C)
    # If nu1 x1 = nu2 x2, the second-lag derivative loss is exactly one power.
    y = sp.Symbol("y", positive=True)
    zero((chi/x)**2-(chi/y)**2-chi**2*(y-x)*(y+x)/(x*x*y*y))
    return 9


def dyadic():
    # Exact sum over Cartesian pairs of exponent indices. The simple
    # difference-majorant proves the linear bound for all J.
    n = 0
    term = F(0)
    for J in range(1,81):
        term += F(1,4)
        for m in range(1,J):
            item = F(2**m, (1+2**m)**2)
            assert item <= F(1,2**m)
            term += 2*item
            n += 1
        assert term < F(9,4)*J
    return n

def powers():
    """Check threshold arithmetic with a rational log surrogate and c2=1.

    Use sigma>=delta, both dyadic with exponents divisible by three.
    ell=1+log_2(1/sigma) is comparable to the natural-log factor.
    L=None denotes known scatter. M and L as ordinary finite counts
    may also be zero. Full, sparse, and lag-two schedule bounds are tested
    at powers of two without estimating any comparison constant.
    """
    checked = 0
    choices = set()
    for a0, b0 in product((2,6,10),(3,6,12,24,48,96,192)):
        r, delta = F(1,2**a0), F(1,2**b0)
        n, N = 2**(2*b0), 2**(2*b0+a0)
        for j in range(0,b0+1,3):
            sigma, ell = F(1,2**j), 1+j
            cubic = F(1,2**((2*b0+4*j)//3))
            assert cubic**3 == delta**2*sigma**4
            assert min(delta,cubic)==(delta if sigma**4>=delta else cubic)
            assert min(delta,cubic,delta*sigma)==delta*sigma
            power = b0+a0//2
            # Square roots for the second count are entered directly.
            schedules = ((0,0),(N-1,0),(0,2**(power-1)),
                         (N//2,2**(power-1)))
            for (N1,root2), M, rootL in product(schedules, (0,1,n),
                                                (0,1,2**(b0//2),2**b0,None)):
                N2 = root2**2
                assert N1+N2 <= N-1
                costs = [delta,cubic]
                if M:
                    costs.append(sigma**2/M)
                if N1:
                    costs.append(1/(N1*r**2*ell**2))
                if N2:
                    costs.append(1/(root2*r**2*ell))
                D = min(costs)
                if rootL==0:
                    k, t2 = 3, D
                    final = D
                else:
                    vcost = F(0) if rootL is None else sigma**2/rootL
                    k = 2 if vcost<=delta*sigma else 3
                    t2 = min(D,max(delta*sigma,vcost))
                    final = min(D,delta*sigma+vcost)
                assert t2<=final<=2*t2 and t2<=sigma**2
                assert n*t2**2<=1 and n*t2**k<=sigma**(2*k-2)
                assert M*t2<=sigma**2
                if k==3:
                    assert rootL is not None and rootL*t2<=sigma**2
                assert N1*r**2*ell**2*t2<=1
                assert N2*r**4*ell**2*t2**2<=1
                assert N*r**6*ell**2*t2**3<=1
                choices.add(k)
                checked += 1
    assert choices == {2,3}
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    print("Exact symbolic identities:", algebra())
    print("Exact dyadic comparisons through J=80:", dyadic())
    print("Schedule and calibration cost tests:", powers())
    print("PASS. No statistical simulation or uniform-estimate verification.")
