"""Outward-rounded bounds and model checks for Sections 12 and 14.
No third-party libraries in from_counts() or from_times(). Inputs denote exact
decimal strings, Fractions, integers or the actual binary floating values.
Supports independent complete periods, without detector or rounding error.
The simulation module is a separate floating-point implementation.
"""
from decimal import Decimal, localcontext, Context, ROUND_HALF_EVEN
from fractions import Fraction as F
from math import isqrt,factorial
from confidence import _dyadic, _coefficients, _matrix, _pd, _grid, _two, prefix_length

SHIFTS=(1,4,16)

def _enclose(x,fn,up):
    # Enclose a monotone correctly rounded Decimal exp or ln. All arithmetic
    # before conversion and after evaluation uses rational endpoints.
    d=Decimal(x.numerator)/Decimal(x.denominator)
    if up:
        return F(fn(d.next_plus()).next_plus())
    return F(fn(d.next_minus()).next_minus())

def _ln(x,up):
    return _enclose(F(x),Decimal.ln,up)

def _exp(x,up):
    return _enclose(F(x),Decimal.exp,up)

def _kl_low(a,p):
    if p==0 and a>0 or p==1 and a<1: return float('inf')
    return ((a*_ln(a/p,False) if a>0 else 0)+
            ((1-a)*_ln((1-a)/(1-p),False) if a<1 else 0))

def _endpoint(a,limit,upper,bits):
    # Move the OUTER endpoint only after certifying it is outside.
    outside=F(int(upper)); inside=a
    for _ in range(bits):
        y=(outside+inside)/2
        if _kl_low(a,y)>limit: outside=y
        else: inside=y
    return outside

def _boxes(n,means,scales,delta,bits):
    b=n.bit_length()-1
    boxes=[]
    for j,((x,y),(l,u)) in enumerate(zip(means,scales)):
        limit=_ln(2*(b+1)*(b+2)*(j+1)*(j+2)/delta,True)/(1<<b)
        lo=_endpoint(max(F(0),x/u),limit,False,bits)*l
        hi=_endpoint(min(F(1),y/l),limit,True,bits)*u
        boxes.append(_dyadic(max(F(0),lo),min(F(1),hi),1<<bits))
    return boxes

def _joint(L,U,w,n):
    # Evaluate D from above at both endpoints. For the last square root
    # we also enclose -log x on both sides. Integer sqrt rounds down.
    if L<=0 or U>=w or w>1: return F(0),False
    alphas=[(-_ln(x,True),-_ln(x,False)) for x in (L,U)]
    if min(a for a,_ in alphas)<=0: return F(0),False
    t=max(F(1,2)+x/(3*(w-x))-1/A for x,(_,A) in zip((L,U),alphas))
    if t<=0: return F(0),True
    den=1<<(n.bit_length()+40)
    def value(a,A):
        z=(a*a/4+a/t)*den**2
        return F(isqrt(z.numerator//z.denominator),den)-3*A/2
    score=min(value(*pair) for pair in alphas)
    return F(min(n*n,max(0,(n*score)//1)),n),False

def _evaluate(n,box,bits,w=None):
    L,U=box[0]
    if L<=0:
        return dict(lower=F(0),reject=False,reason="zero endpoint",prefix=0)
    u,v=_coefficients(box,1<<bits)
    best=_two(box,n,1<<bits)
    win=2 if best else 0
    for k in range(1,len(box)+1):
        X=_matrix(u,k,+1)
        if not _pd(X):
            return dict(lower=F(0),reject=True,reason="X upper",prefix=k)
        score=_grid(X,_matrix(v,k,-1),n)
        if score>best: best,win=score,k
    if w is not None:
        score,rej=_joint(L,U,w,n)
        if rej: return dict(lower=F(0),reject=True,reason="D upper",prefix=3)
        if score>best: return dict(lower=score,reject=False,reason="joint",prefix=3)
    return dict(lower=best,reject=False,reason="box",prefix=win)

def _setup(n,delta):
    if type(n) is not int or n<1 or not 0<F(delta)<1: raise ValueError("Check n,delta")
    bits=36+n.bit_length()
    return F(delta),bits,localcontext(Context(prec=bits+8,rounding=ROUND_HALF_EVEN))

def from_counts(n,counts,delta="0.05"):
    """Counts start at zero ticks. Total n must include the overflow category."""
    err,bits,context=_setup(n,delta)
    if not 1<=len(counts)<=n or any(type(k) is not int or k<0 for k in counts) or sum(counts)>n:
        raise ValueError("Invalid histogram")
    with context:
        means=[(F(k,n),F(k,n)) for k in counts]
        box=_boxes(n,means,[(F(1),F(1))]*len(means),err,bits)
        return _evaluate(n,box,bits)

def _time_stats(n,ys,m,bits,joint):
    den=1<<bits
    ls=[F(0)]*m; us=[F(0)]*m; log=[F(0)]*len(SHIFTS)
    count=0
    for t in ys:
        if t<=0: raise ValueError("Times must be positive")
        count+=1
        if t>=max(4*m*m,2*bits):
            # j log t <= j sqrt(t) <= t/2
            row=[(F(0),F(1,den))]*m
        else:
            a,b=_exp(-t,False),_exp(-t,True)
            row=[]
            for j in range(m):
                row.append(_dyadic(a,b,den))
                a*=t/(j+1); b*=t/(j+1)
        for j,(a,b) in enumerate(row):
            ls[j]+=a; us[j]+=b
        if joint:
            Z=max(F(0),row[0][0]-row[1][1]+3*row[2][0])
            for i,c in enumerate(SHIFTS):
                log[i]+=(_ln(c+Z,False)*den//1)
    if count!=n: raise ValueError("Incorrect stream length")
    return list(zip([z/n for z in ls],[z/n for z in us])),[z/den for z in log]

def from_times(times,rate,delta="0.05",m=None,joint=True):
    """Supply inference times only, after fixing the rate on independent data.
    m is fixed by design. All turns must be positive. Do not use the result
    for selecting among rates on the same sample without an error budget.
    """
    n=len(times); rate=F(rate)
    err,bits,context=_setup(n,delta)
    if m is None: m=max(3,prefix_length(n))
    if rate<=0 or type(m) is not int or m<(3 if joint else 1):
        raise ValueError("Invalid rate or prefix")
    with context:
        stats,sums=_time_stats(n,(F(t)*rate for t in times),m,bits,joint)
        M=[(F(1),F(1))]
        for j in range(1,m):
            r=F(j**j,factorial(j))
            M.append((_exp(-F(j),False)*r,_exp(-F(j),True)*r))
        w=None
        if joint:
            err/=2
            adj=_ln(err/len(SHIFTS),False)
            w=max(_exp((z+adj)/n,False)-c for z,c in zip(sums,SHIFTS))
        box=_boxes(n,stats,M,err,bits)
        return _evaluate(n,box,bits,w)
