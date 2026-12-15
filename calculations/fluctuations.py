"""Section 16. Independently expand the one-step hitting-time quadratic.
Integer/rational checks for the six-state example and coefficient identities.
High-precision illustration of simultaneous approximation at orders 3 to 12.
"""
from fractions import Fraction as F
from math import comb, factorial
from confidence import _log

def direct(u,w,d,h,n,p,one):
    # One step has mgf M satisfying w M^2 - (u+w-t-dt/(h-t)) M + u=0.
    a=[one]
    l=[one-one]
    for k in range(1,p+1):
        trap=sum(d*a[k-i]/h**i for i in range(1,k+1))
        sq=sum(a[i]*a[k-i] for i in range(1,k))
        a.append((a[k-1]+trap+w*sq)/(u-w))
        l.append(a[k]-sum((i*l[i]*a[k-i] for i in range(1,k)),one-one)/k)
    return [n*factorial(i)*l[i] for i in range(1,p+1)]

def cat(i):return comb(2*i,i)//(i+1)

def num(j,x):
    return sum(comb(j-1,i)*cat(i)*(x-1)**(j-1-i) for i in range(j))

def exact():
    k=direct(*map(F,(9,1,39,1)),3,4,F(1))
    assert all(isinstance(v,F) for v in k) and k==[15,123,2019,53631]
    lo,hi=_log(F(9),2**120)
    s2=k[2]**2/k[1]**3
    z=k[3]/k[1]**2
    assert F("3.79993793")**2<3*lo*s2<3*hi*s2<F("3.79993794")**2
    assert F("23.36691479")<3*lo*z<3*hi*z<F("23.36691480")
    print("Six-state cumulants:",*[int(c) for c in k])
    print("Normalized skewness (3.79993793,3.79993794), excess kurtosis (23.36691479,23.36691480)")
    r=[1,0]
    for i in range(2,34):
        ri=sum((-1)**(i-j)*comb(i,j)*cat(j) for j in range(i+1))
        assert ri>0 and (i+1)*ri==(i-1)*(2*r[-1]+3*r[-2])
        r.append(ri)
    for j in range(3,34):
        assert 2*(j-1)*cat(j-2)<j*cat(j-1)
        for i in range(j):
            assert comb(j-1,i)*r[i]==sum(comb(j-1,k)*cat(k)*comb(j-1-k,i-k)*(-1)**(i-k) for k in range(i+1))
    assert F(3722419,10**6)**4 < 192 < F(3722420,10**6)**4
    print("All polynomial coefficients checked through order 33.")

def sequence():
    from mpmath import mp
    mp.dps=110
    A=mp.mpf(6)
    for x in (mp.sqrt(3),mp.mpf(2)):
        v=2*x/A
        for n in (4,16,64,512,8192,1048576):
            theta=mp.one/n
            bias=mp.tanh(A/(2*n))
            b=bias/n
            xi=v/2-1/(2*n*bias)
            h=(1-theta)/xi
            c=1/(b*theta)
            k=direct(c*(1+bias)/2,c*(1-bias)/2,h*(1-theta)/theta,h,n,12,mp.one)
            assert abs(k[0]-1)+abs(k[1]-v)<mp.mpf('1e-90')
            err=[A**(j-1)*k[j-1]/(factorial(j)*num(j,x))-1 for j in range(3,13)]
            assert min(err)>0
            print("x",mp.nstr(x,9),"length",n,"max relative excess",mp.nstr(max(err),9))
        assert max(err)<mp.mpf("0.00001")

def exact_input():
    from mpmath import mp
    from cost import Observations
    for digits in (100,170):
        mp.dps=digits
        def f(z):
            s=4*(1-z)
            return (18/(s+10+mp.sqrt((s+4)*(s+16))))**3
        ans=Observations(counts=[(4,mp.taylor(f,mp.zero,7))]).infimum()
        assert mp.mpf('6.5915515')<ans<mp.mpf('6.5915525')
        print("Eight exact inputs, precision",digits,mp.nstr(ans,18))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    exact()
    sequence()
    exact_input()
