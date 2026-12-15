"""Section 18. Anytime lower limit using the two events C=0 and C=1.
Python standard library only. All logs and exponentials are bracketed.
For a combined 95% procedure use the default allocation in improved_counts.
"""
from fractions import Fraction as F
from decimal import Context,localcontext,ROUND_HALF_EVEN
from certify_clock import _ln,_exp,from_counts

def _line(B,a):
    return (a*(B+a)/(B+2*a)-F(1,4),
            F(1,2)*(1+B*B/(B+2*a)**2))

def Gupper(B,bits=44):
    # The maximizer is bracketed by the unique zero of H-1/4-H'.
    lo,hi=F(1,2),F(3)
    for _ in range(bits):
        x=(lo+hi)/2
        value,slope=_line(B,x)
        if value<slope:
            lo=x
        else:
            hi=x
    return _exp(-lo,True)*_line(B,hi)[0]

def threshold(n,n0,n1,error):
    # log of the geometric mean, bounded from below
    x=(_ln(F(error),False)+n0*_ln(F(79,80),False)+n1*_ln(F(21,20),False))/n
    return 20*(_exp(x,False)-1)

def contrast(n,n0,n1,error="0.025"):
    """Only two bins and the total n are needed. Returns a Fraction.
    'error' is the error allowance for this contrast alone.
    """
    if any(type(k) is not int or k<0 for k in (n,n0,n1)) or not 0<n or n0+n1>n or not 0<F(error)<1:
        raise ValueError("Check total, zero count, one count, error.")
    bits=36+n.bit_length()
    with localcontext(Context(prec=bits+8,rounding=ROUND_HALF_EVEN)):
        floor=threshold(n,n0,n1,F(error))
        l,h=0,n*n+1
        while l+1<h:
            j=(l+h)//2
            if Gupper(F(j,n),bits)<floor:
                l=j
            else:
                h=j
        return F(l,n)

def improved_counts(n,counts,delta="0.05"):
    """Combine the growing KL box with a time-uniform lower score.
    The rejection flag is kept separately from the numerical contrast.
    """
    if not 0<F(delta)<1: raise ValueError("Need delta between zero and one")
    sub=F(delta)/2
    result=from_counts(n,counts,sub)
    if len(counts)>=2:
        score=contrast(n,counts[0],counts[1],sub)
        if score>result["lower"]:
            return dict(lower=score,reason="contrast",prefix=2,reject=result['reject'])
    return result
