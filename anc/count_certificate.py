"""Reproduce all probabilities in Section 18 by rational inequalities.
No Monte Carlo, external files or floating-point decisions. Run with assertions on.
"""
from fractions import Fraction as F
from math import comb, isqrt, factorial
from confidence import _log
from pulse import contrast, improved_counts

N=10000
D=10**15
Q=10**26
HALF=F(1,2)
B=2**106

def floor(t): return t.numerator//t.denominator
def ceil(t): return -floor(-t)
def logbounds(x):
    if x<1:
        l,u=_log(1/x,B);return -u,-l
    return _log(x,B)

def law(m0,w,n,root,limit=8):
    # Step transform a solves w a^2 - (u+w+4-4z) a + u = 0.
    a=[m0]
    for k in range(1,limit):
        a.append((4*a[k-1]+w*sum(a[j]*a[k-j] for j in range(1,k)))/root)
    p=[F(1)]+[F(0)]*(limit-1)
    for _ in range(n):
        p=[sum(a[i]*p[j-i] for i in range(j+1)) for j in range(limit)]
    return p

def true_box():
    lo=F(isqrt(160*D**2),D)
    hi=lo+F(1,D)
    assert lo*lo<160<hi*hi
    # Recursion monotone in first coefficient, antitone in positive root.
    l=law((14-hi)/2,F(1),3,hi)
    u=law((14-lo)/2,F(1),3,lo)
    return [(F(floor(x*D),D),F(ceil(y*D),D)) for x,y in zip(l,u)]

def competitor(u,w,n,a):
    assert 0<a<1 and w*a*a-(u+w+4)*a+u==0
    root=u+w+4-2*w*a
    assert root>0
    return law(a,w,n,root)

def below(n,p):
    """Integer lower masses divided by a common integer denominator.
    Mode-normalized weights are propagated outwards by ratios <=1.
    Rounding down loses <= n units per weight; enlarge the denominator.
    """
    assert 0<p<1
    a,b=p.numerator,p.denominator-p.numerator
    m=(n+1)*a//(a+b)
    z=[0]*(n+1);z[m]=Q
    for i in range(m,0,-1):
        z[i-1]=(z[i]*(i*b))//((n-i+1)*a)
        if not z[i-1]: break
    for i in range(m,n):
        z[i+1]=(z[i]*((n-i)*a))//((i+1)*b)
        if not z[i+1]: break
    return z,sum(z)+(n+1)*n

def lower_binom(n,p,start,stop):
    if start>stop:return F(0)
    if start==0 and stop==n:return F(1)
    z,den=below(n,p)
    return F(sum(z[start:stop+1]),den)

def radius(m):
    b=logbounds(F(80*N*N*m))[0]/(2*N)
    den=10**9
    result=F(isqrt(floor(b*den*den)),den)
    assert result**2<=b
    return result

def cover(P,q):
    # Coordinate j first enters at m=j+1. An upper bound on the
    # aggregate tail controls all remaining categories, of any length.
    loss=F(0); rows=[]
    for j,((pl,pu),t) in enumerate(zip(P,q)):
        r=radius(j+1)
        a=max(0,floor((t-r)*N)+1)
        b=min(N,ceil((t+r)*N)-1)
        loss+=2-lower_binom(N,pl,a,N)-lower_binom(N,pu,0,b)
        rows.append((a,b))
    cut=len(q)
    assert 0<1-sum(q)<radius(cut+1)
    tail=1-sum(pl for pl,_ in P)
    cap=ceil(N*radius(cut+1))-1
    loss+=1-lower_binom(N,tail,0,cap)
    print("Allowed frequency numerators and tail cap:",rows,cap)
    return 1-loss

def invexp(a):
    return 1/sum(a**j/factorial(j) for j in range(25))

def cap(B0):
    lo,hi=HALF,F(3)
    h=lambda x:x*(B0+x)/(B0+2*x)
    hp=lambda x:HALF*(1+(B0/(B0+2*x))**2)
    for _ in range(32):
        x=(lo+hi)/2
        if h(x)-F(1,4)<hp(x):lo=x
        else:hi=x
    assert h(lo)-F(1,4)<hp(lo) and h(hi)-F(1,4)>=hp(hi)
    return (h(hi)-F(1,4))*invexp(lo)

def success(P):
    # Increasing N1 and decreasing N0 improve the score. The adverse
    # trinomial replaces p0 by its upper and p1 by its lower endpoint.
    p0=P[0][1];p1=P[1][0]
    cond=p1/(1-p0)
    assert 0<cond<1
    z,den=below(N,p0)
    gain=logbounds(F(21,20))[0]
    penalty=logbounds(F(80,79))[1]
    charges=[N*logbounds(1+v/20)[1]+logbounds(F(40))[1] for v in (F(24,125),F(1,5))]
    out=[0,0]
    for k in range(2650,3551):
        terms,total=below(N-k,cond)
        for j,c in enumerate(charges):
            threshold=floor((c+k*penalty)/gain)+1
            # Rounding each of these 901 contributions down stays conservative.
            out[j]+=Q*z[k]*sum(terms[threshold:])//(total*den)
    return [F(i,Q) for i in out]

def show(x,d=9):
    a=floor(x*10**d)
    return str(a//10**d)+"."+str(a%10**d).zfill(d)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    P=true_box()
    q=competitor(F(165),F(275,2),12,F(10,11))
    q3=competitor(F(8448,685),F(704,137),3,F(11,16))
    assert 1-sum(q)<F(25,1000) and ceil(N*radius(9))-1==353
    old=cover(P,q); other=cover(P,q3)
    print("Simultaneous box inclusion lower bounds (12,3):",show(old),show(other))
    assert old>F(995631,1000000) and other>F(996708,1000000)
    c=12*logbounds(F(6,5))[1]
    assert c<F(218786,100000) and c/(6*logbounds(F(3))[0])<F(332,1000)
    assert 3*logbounds(F(12,5))[1]<F(26265,10000)
    assert cap(F(11,5))<F(24,125) and cap(F(26265,10000))<F(1,5)
    assert cap(F(22001,10000))<F(24,125) and cap(F(26266,10000))<F(1,5)
    a,b=success(P)
    print("Score success lower bounds, at 2.2 and 2.6265:",show(a),show(b))
    print("Paired lower bound on beating every baseline prefix:",show(a+old-1))
    assert F(6,5)*c<F(26265,10000) and b+old-1>F(6013,10000)
    print("Paired lower bound on >1.2 times every baseline prefix:",show(b+old-1))
    assert a>F(967269,1000000) and b>F(605690,1000000) and a+old-1>F(9629,10000)
    val=improved_counts(10**4,[3082,2923,1898,1054])
    assert val['lower']>=contrast(10000,3082,2923) and not val['reject']
    print("Rounded count illustration:",val)
