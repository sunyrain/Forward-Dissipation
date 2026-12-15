"""LP illustrations for the proposed addendum, pages 6-8.

Run python -B linear_inference.py. Requires NumPy and SciPy.
Floating-point HiGHS results are diagnostic. No rounding certificate is
claimed. Pass only genuine first-count prefixes, not conditional frequencies.
"""
from math import comb, log, sqrt
import numpy as np
from numpy.polynomial.polynomial import polyval
from scipy.optimize import linprog


def budget(m,d):
    if m<3 or d<0:
        raise ValueError("need m>=3, d>=0")
    return min(2*(m+2*d),m+6*d+1)


def rows(m,d):
    eye=np.eye(m+3*d+3)
    return np.split(eye,[m+d+1,m+2*d+2])


def solve(obj,ub,eq):
    return linprog(obj,A_ub=np.array([x for x,b in ub]),
                   b_ub=np.array([b for x,b in ub]),
                   A_eq=np.array([x for x,b in eq]),
                   b_eq=np.array([b for x,b in eq]),bounds=(0,None),
                   method="highs",options={"primal_feasibility_tolerance":1e-9,
                                           "dual_feasibility_tolerance":1e-9})


def confidence_lp(q,m,d,ell,alpha=.05,*,fixed_time=False,eta=None):
    """Diagnostic endpoints for rho from a unit counter, Proposition D.

    Optional eta overrides concentration, e.g. eta=0 for population tests.
    Return the conservative [0,1] fallback on numerical failure or emptiness.
    """
    q=np.asarray(q,dtype=float)
    p=budget(m,d)
    if q.ndim!=1 or len(q)<p or np.any(q<0) or q.sum()>1+1e-12:
        raise ValueError("supply a valid prefix of length >= p")
    if ell<1 or not 0<alpha<1:
        raise ValueError("ell must be positive and alpha in (0,1)")
    q=q[:p]
    if eta is None:
        j=int(ell).bit_length()-1
        eta=(sqrt(log(2*p/alpha)/(2*ell)) if fixed_time else
             sqrt(2**j*log(2*p*(j+1)*(j+2)/alpha))/ell)
    if eta<0: raise ValueError("negative tolerance")
    P,D,E=rows(m,d)
    obj=E.sum(0)
    eq=[(D.sum(0),1.),(P[0]-D[0]-E[0],0.)]
    ub=[(obj,1.)]
    slack=eta*(2**(m+d)*P.sum(0)+2**(d+1)*obj)

    def at_one_minus_z(block,prefix):
        F=np.array([[(-1)**i*comb(j,i) if j>=i else 0
                     for j in range(len(block))] for i in range(p)])
        return np.column_stack([np.convolve(col,prefix)[:p]
                                for col in (F@block).T])

    err=(at_one_minus_z(P,q)-at_one_minus_z(D,[1.])
         -at_one_minus_z(E,np.convolve(q,q)))
    for row in err:
        ub.extend([(row-slack,0.),(-row-slack,0.)])
    left,right=solve(obj,ub,eq),solve(-obj,ub,eq)
    if not left.success or not right.success or right.fun>=0:
        return 0.,1.
    return max(0.,left.fun),min(1.,-right.fun)


def calibration(s,q,m,d,umin,umax):
    """Fit (P,D,E) to no-tick frequencies at distinct positive rates."""
    s,q=map(lambda x:np.asarray(x,dtype=float),(s,q))
    if not 0<umin<umax or len(s)!=len(q) or len(set(s))<budget(m,d):
        raise ValueError("check support bounds and number of distinct rates")
    if np.any(s<=0) or np.any(s>1) or np.any(q<0) or np.any(q>1):
        raise ValueError("rates in (0,1], no-tick frequencies in [0,1]")
    P,D,E=[np.pad(z,((0,0),(0,1))) for z in rows(m,d)]
    kd=max(1.,((1+2*d*umax)/umin)**d)
    kp=kd*(1+((1+(d+2)*umax)/umin)**m)
    obj=np.zeros(P.shape[1])
    obj[-1]=1.
    eq=[(D[0],1.),(P[0]-D[0]-E[0],0.)]
    ub=[(P.sum(0),kp),(D.sum(0),kd),(E.sum(0)-D.sum(0),0.)]
    for rate,y in zip(s,q):
        r=y*polyval(rate,P)-polyval(rate,D)-(y*y)*polyval(rate,E)
        # Scale the common slack so tiny residuals are visible to HiGHS.
        ub.extend([(1e4*r-obj,0.),(-1e4*r-obj,0.)])
    answer=solve(obj,ub,eq)
    if not answer.success: raise ArithmeticError(answer.message)
    return P@answer.x,D@answer.x,E@answer.x


def estimate(P,D,t,tick_fraction,m,umin,umax,K0):
    """Read out the calibrated estimate. t is the square root of the clock rate."""
    if not (0<t<=1 and 0<=tick_fraction<=1):
        raise ValueError("invalid rate or probability")
    upper=min(K0*t,1-(umin/umax)**m)
    p=tick_fraction
    if p==0: a=upper
    elif p==1: a=0.
    else:
        # Evaluate (R(s)-R(0))/s without subtracting near-equal transforms.
        z=P.copy()
        z[:len(D)]-=P[0]/D[0]*D
        G=polyval(t*t,z[1:])/polyval(t*t,D)
        a=np.clip(t*t*G/p-p/(1-p),0.,upper)
    return -np.log1p(-a)


def check():
    from check_extensions import stall_coefficients
    # Stall on a bare ring, exactly four initial coefficients plus the free zero.
    q=np.array(list(map(float,stall_coefficients(48)[:4])))
    lo,hi=confidence_lp(q,3,0,1000,eta=0.)
    assert abs(1-lo)<1e-6 and abs(1-hi)<1e-6
    for ell in [1024,10**12,10**16]:
        interval=confidence_lp(q,3,0,ell)
        print("At the true probability vector, ell =",ell,"LP rho range",interval)
        assert interval[1]>1-1e-7
    # Known independent truth: three ring sites, one passive leaf at site one.
    m,d=3,1
    u,w,b,h=1.5,1.1,.8,.4
    B=m*log(u/w)
    rho=(w/u)**m
    def phi(s):
        x=s+u+w
        R=(x**3-3*u*w*x+b*s/(s+h)*(x*x-u*w))/u**3
        return 2/(R+np.sqrt(R*R-4*rho))
    s=np.array([.001,.02,.06,.13,.24,.4,.56,.74,.9,1.])
    assert len(s)==budget(m,d)
    z=calibration(s,phi(s),m,d,.3,2.)
    t=.25
    Ahat=estimate(*z[:2],t,1-phi(t*t),m,.3,2.,8)
    print("One passive leaf: true A",B,"calibrated A",Ahat)
    assert abs(Ahat-B)<1e-5
    assert abs(z[2][0]-rho)<1e-5
    # Perturbation test with data from two independent binomial batches.
    rng=np.random.default_rng(20261215)
    n=100000
    Z=calibration(s,rng.binomial(n,phi(s))/n,m,d,.3,2.)
    Ah=estimate(*Z[:2],t,rng.binomial(n,1-phi(t*t))/n,m,.3,2.,8)
    assert 0<=Ah<=m*log(2/.3)+1e-10
    print("Single noisy calibration check at a fixed t, estimated A",Ah)


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled.")
    check()
