"""Rational checks for all reported moment bounds and all plotted realizations.

Python 3.10 or later. No external dependency. Inputs are exact fractions.
Run without -O. 'check_P' tests matrix positivity using exact Schur complements.
"""
from fractions import Fraction as F
from math import factorial


def coeffs(p, n=3):
    """Coefficients of L(t) for rates 9, 1. L'=n/sqrt(64-20t+t^2)."""
    c=[F(n,8)]
    for j in range(1,p):
        c.append((10*(2*j-1)*c[-1]-(j-1)*(c[j-2] if j>=2 else F(0)))/(64*j))
    return [a/(i+1) for i,a in enumerate(c)]


def convolution(v):
    return [sum((v[k]*v[i-1-k] for k in range(i)), F(0)) for i in range(len(v))]


def matrix(a,e):
    q=(len(a)+1-e)//2
    return [[a[i+j+e] for j in range(q)] for i in range(q)]


def positive(a):
    """Strict positive definiteness by symmetric elimination."""
    while a:
        t=a[0][0]
        if t<=0:
            return False
        a=[[a[i][j]-a[i][0]*a[0][j]/t for j in range(1,len(a))]
            for i in range(1,len(a))]
    return True


def check_P(a):
    return positive(matrix(a,0)) and positive(matrix(a,1))


def bounds(p, precision=28):
    """Enclose the infimum for p moments by rational bisection."""
    u=coeffs(p)
    sq=convolution(u)
    assert check_P(u)
    def valid(t):
        return check_P([t*x-y for x,y in zip(u,sq)])
    lo,hi=F(0),F(8)
    assert not valid(lo) and valid(hi)
    while (hi-lo)*10**precision>=1:
        t=(lo+hi)/2
        if valid(t):
            hi=t
        else:
            lo=t
    assert valid(hi) and not valid(lo)
    return lo,hi


def sqrt_series(k):
    """sqrt(64-20t+t^2) through degree k."""
    v=[F(8)]
    for j in range(1,k+1):
        h={1:-20,2:1}.get(j,0)
        v.append((F(h)-sum(v[i]*v[j-i] for i in range(1,j)))/16)
    return v


def sigma(d):
    """Moments of the measure with the extra endpoint mass."""
    p=2*d
    v=sqrt_series(p)
    rho=[(F(5 if i==1 else 0)-4*v[i])/82 for i in range(1,p+1)]
    o=[F(8,41)]
    for y in rho:
        o.append((o[-1]-y)/4)
    assert o[0]-(F(1)-F(15,41))/4==F(3,82)
    return o


def solve(M,v):
    a=[row[:]+[b] for row,b in zip(M,v)]
    for j in range(len(v)):
        assert a[j][j]!=0
        a[j]=[t/a[j][j] for t in a[j]]
        for i in range(len(v)):
            if i!=j:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def exact_clock(d):
    """Produce H_d(-t) as a rational function, with d positive trap nodes."""
    a=sigma(d)
    assert positive(matrix(a,0))
    assert positive(matrix(a,1))
    assert positive(matrix([a[i]/4-a[i+1] for i in range(2*d)],0))
    # Orthogonal polynomial for x*sigma. The compressed multiplication
    # operator has spectrum strictly between zero and 1/4.
    P=solve(matrix(a,1),[-a[i+d+1] for i in range(d)])+[F(1)]
    for j in range(d):
        assert sum(w*a[i+j+1] for i,w in enumerate(P))==0
    D=P[::-1]
    rho=[a[i]-4*a[i+1] for i in range(2*d)]
    # (1-H_d(-t))/t has Taylor coefficients rho through degree 2d-1.
    num=[sum(D[i]*rho[j-i] for i in range(min(j,d)+1)) for j in range(2*d)]
    assert all(x==0 for x in num[d+1:])
    U=[D[i]-(num[i-1] if i else 0) for i in range(d+1)]+[-num[d]]
    eval4=lambda q:sum(x*4**i for i,x in enumerate(q))
    assert eval4(D)>0 and eval4(U)/eval4(D)==F(9,41)
    assert num[d]/D[d]>0
    # Check targets independently through the homogeneous first-passage identity.
    # gamma(t)=exp(L(t)/3)=(10-t-sqrt(64-20t+t^2))/2.
    # H_d(-t)=(81/gamma+gamma)/82 through 2d.
    gam=[(F({0:10,1:-1}.get(i,0))-x)/2 for i,x in enumerate(sqrt_series(2*d))]
    assert gam[0]==1
    def mul(f,g,k):
        return sum(f[i]*g[k-i] for i in range(len(f)) if 0<=k-i<len(g))
    gg=[mul(gam,gam,j) for j in range(2*d+1)]
    gg[0]+=81
    for j in range(2*d+1):
        assert 82*mul(U,gam,j)==mul(D,gg,j)
    if d==1:
        assert D==[1,-F(29,128)]
        assert rho[0]==F(145,1189) and rho[1]==F(9,1189)*F(29,128)
        assert num[1]/D[1]==F(136,1189)
        # Backbone rates 2349/272 and 29/272, branch rates 144/493 and 128/29.
        assert F(2349+29,272)==F(1189,136)
        assert F(144,493)/F(128,29)/F(1189,136)==F(9,1189)
    return U,D


def text_ratio(x,digits,up=False):
    t=x*10**digits
    w=-((-t.numerator)//t.denominator) if up else t.numerator//t.denominator
    return str(w//10**digits)+'.'+str(w%10**digits).zfill(digits)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    u=coeffs(3)
    mu,v,z=[x*factorial(i+1) for i,x in enumerate(u)]
    print('Mean, variance, third cumulant',mu,v,z)
    print('Two- and three-moment thresholds squared', (2*mu**2/v)**2,
          12*mu**4/(2*mu*z-3*v*v))
    last=F(0)
    for p in range(2,17):
        a,b=bounds(p)
        assert b>=last
        last=a
        print('p=%2d'%p, text_ratio(a,20),text_ratio(b,20,True))
    for d in (1,2,3,4,6,8):
        U,D=exact_clock(d)
        print('Exact double-affinity clock, leaves per site',d,
              'orders matched',2*d,'edge value 9/41')
    print('All rational tests passed.')
