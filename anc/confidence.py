"""A certified lower confidence sequence from one Poisson counter (Hoeffding baseline in Section 13).

Only the Python standard library is used. At each sample size n, supply counts
for outcomes 0,...,m-1, as well as n including the overflow category.
Choose m in advance as a function of n. The time unit sets the clock rate to 1.
The output is a Fraction rounded down on the grid j/n, capped at n.
"""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import accumulate
from functools import lru_cache


def prefix_length(n):
    """Example deterministic choice; any diverging m(n) between 1 and n works."""
    if type(n) is not int or n < 1:
        raise ValueError("Need a strictly positive integer n")
    return 1 + isqrt(n.bit_length()-1)


def _dyadic(a,b,den):
    return F((a*den)//1,den), -F((-b*den)//1,den)


def _log_reduced(x,terms):
    # 1<=x<=2, 0<=z<=1/3. Geometric majorant for the omitted positive tail.
    z=(x-1)/(x+1)
    t=z
    v=F(0)
    for k in range(terms):
        v+=2*t/(2*k+1)
        t*=z*z
    return v,v+2*t/((2*terms+1)*(1-z*z))


@lru_cache(maxsize=16)
def _log2(terms):
    return _log_reduced(F(2),terms)


def _log(x,den):
    """Dyadic outer bounds for log(x) when x>=1 is rational."""
    x=F(x)
    if x<1:
        raise ValueError("Expected log argument >= 1")
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < 1<<k:
        k-=1
    terms=den.bit_length()//3+3
    lo,hi=_log_reduced(x/(1<<k),terms)
    a,b=_log2(terms)
    return _dyadic(lo+k*a,hi+k*b,den)


def _box(n,counts,delta,den):
    # The baseline in Section 13 with the log and square root rounded outwards.
    upper=_log(4*n*n*len(counts)/delta,den)[1]
    radius=F(1+isqrt((den*den*upper)//(2*n)),den)
    return [(max(F(0),F(k,n)-radius),min(F(1),F(k,n)+radius)) for k in counts]


def _add(a,b):
    return a[0]+b[0],a[1]+b[1]


def _scale(k,a):
    x,y=k*a[0],k*a[1]
    return min(x,y),max(x,y)


def _mul(a,b):
    x=[u*v for u in a for v in b]
    return min(x),max(x)


def _sum(items):
    out=(F(0),F(0))
    for x in items:
        out=_add(out,x)
    return out


def _coefficients(box,den):
    # f(1-z)=-log P(z). P'=-Pf' as a power series in z.
    lo,hi=box[0]
    if lo<=0:
        raise ValueError("p0 must be bounded away from zero")
    inv=1/hi,1/lo
    f=[(_log(inv[0],den)[0],_log(inv[1],den)[1])]
    for j in range(1,len(box)):
        tail=_sum(_scale(F(i,j),_mul(f[i],box[j-i])) for i in range(1,j))
        bounds=_scale(-1,_mul(inv,_add(box[j],tail)))
        f.append(_dyadic(*bounds,den))
    negsq=[_scale(-1,_sum(_mul(f[i],f[j-i]) for i in range(j+1))) for j in range(len(f))]
    # Division by (1-z) takes cumulative sums.
    return list(accumulate(f,_add)),list(accumulate(negsq,_add))


def _matrix(d,k,sign):
    # Single-clock binomial formula of Section 2, restricted to the prefix k.
    zero=(F(0),F(0))
    h=[_sum(_scale((-1)**i*comb(k-1-j,i),d[j+i]) for i in range(k-j))
       for j in range(k)]
    rows=[]
    for i in range(k):
        row=[h[(i+j)//2] if (i+j)%2==0 else zero for j in range(k)]
        mid=[(a+b)/2 for a,b in row]
        mid[i]+=sign*sum((b-a)/2 for a,b in row)
        rows.append(mid)
    return rows


def _pd(a):
    # Positive pivots of rational Schur complements, with no tolerance.
    while a:
        p=a[0][0]
        if p<=0:
            return False
        a=[[x-r[0]*y/p for x,y in zip(r[1:],a[0][1:])] for r in a[1:]]
    return True


def _grid(X,Y,n):
    if not _pd(X):
        return F(0)
    # j/n <= largest generalized eigenvalue iff (j/n)X-Y is not positive definite.
    lo,hi=0,n*n+1
    while hi-lo>1:
        j=(lo+hi)//2
        trial=[[F(j,n)*x-y for x,y in zip(u,v)] for u,v in zip(X,Y)]
        if _pd(trial):
            hi=j
        else:
            lo=j
    return F(lo,n)


def _two(box,n,den):
    # Equation (7), evaluated on the SAME simultaneous probability box.
    if len(box)<2 or not box[0][0]:
        return F(0)
    a=_log(1/box[0][0],den)[1]
    d=box[1][0]/box[0][1]
    if d>=a:  # impossible on coverage
        return F(0)
    score=d*d/(a-d)+d-a
    return F(max(0,min(n*n,(score*n)//1)),n)


def _prefix_bound(u,v,n):
    return max(_grid(_matrix(u,k,1),_matrix(v,k,-1),n) for k in range(1,len(u)+1))


def lower(n,counts,delta="0.05"):
    """Return an exact rational lower confidence limit on the affinity A.

    n independent turns observed with the same independent Poisson clock rate.
    counts[j] counts turns with j ticks, 0<=j<m. Include all turns in n.
    Use a fixed confidence level and a deterministic prefix length at each n.
    """
    delta=F(delta)
    counts=tuple(counts)
    if not 0<delta<1 or type(n) is not int or not 1<=len(counts)<=n:
        raise ValueError("Require 0<delta<1 and 1<=len(counts)<=n")
    if any(type(k) is not int or k<0 for k in counts) or sum(counts)>n:
        raise ValueError("Invalid count histogram")
    den=1<<(24+n.bit_length())
    box=_box(n,counts,delta,den)
    if not box[0][0]:
        return F(0)
    u,v=_coefficients(box,den)
    return max(_prefix_bound(u,v,n),_two(box,n,den))


def _check():
    from mpmath import mp
    from clocks import direct,phi
    from cost import Observations
    mp.dps=105
    def val(x):
        return mp.mpf(x.numerator)/x.denominator
    def check_psd(a):
        return min(mp.eigsy(a,eigvals_only=True))>=0
    def raw_matrix(coords):
        k=len(coords)
        return mp.matrix([[coords[(i+j)//2] if (i+j)%2==0 else 0
                          for j in range(k)] for i in range(k)])
    for z in [F(1),F(3,2),F(2),F(19,3),F(2**60+17),F(993000012345679,135)]:
        lo,hi=_log(z,2**74)
        assert val(lo)<=mp.log(val(z))<=val(hi)
    assert lower(1,[0])==0 and lower(10,[0,1,3])==0
    assert lower(10**4,[3082,2923,1898,1054])==F(4868,10**4)
    assert lower(10**6,[308155,292342,189830,105419,54030])==F(2918597,10**6)
    assert _grid([[F(1)]],[[F(3,2)]],10)==F(3,2)
    assert _grid([[F(1)]],[[F(-1)]],10)==0
    assert _grid([[F(1)]],[[F(13)]],10)==10
    assert _grid([[F(0)]],[[F(2)]],10)==0
    try:
        lower(10,[8,4])
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid histogram was accepted")
    rows=0
    print("Deterministic rounded population histograms, not simulated trajectories.")
    for power in (4,6,9,12,18):
        n=10**power
        m=prefix_length(n)
        p=mp.taylor(lambda z:phi(4*(1-z)),mp.zero,m-1)
        counts=[int(mp.nint(x*n)) for x in p]
        box=_box(n,counts,F(1,20),1<<(24+n.bit_length()))
        assert all(val(a)<x<val(b) for x,(a,b) in zip(p,box))
        u,v=_coefficients(box,1<<(24+n.bit_length()))
        for k in range(1,m+1):
            X,Y=direct(p[:k],mp.one)
            xm=mp.matrix([[val(y) for y in r] for r in _matrix(u,k,+1)])
            ym=mp.matrix([[val(y) for y in r] for r in _matrix(v,k,-1)])
            assert check_psd(xm-raw_matrix(X))
            assert check_psd(raw_matrix(Y)-ym)
            rows+=1
        basic=_prefix_bound(u,v,n)
        direct_two=_two(box,n,1<<(24+n.bit_length()))
        a=-mp.log(p[0])
        d=p[1]/p[0]
        assert 0<=val(direct_two)<=max(mp.zero,a*(2*d-a)/(a-d))
        score=lower(n,counts)
        assert score==max(basic,direct_two)
        oracle=Observations(counts=[(4,p)]).infimum()
        assert 0<=val(score)<=oracle<6*mp.log(3)
        print("n=10^%d, m=%d, matrix=%s, two=%s, combined=%s" %
              (power,m,mp.nstr(val(basic),10),mp.nstr(val(direct_two),10),mp.nstr(val(score),10)))
    print("Checked %d matrix enclosures against independent population series."%rows)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    _check()
