"""High-precision cross-checks of the manuscript. No simulations or fitting."""
from mpmath import mp
from math import prod
from cost import Observations, exponent
from certify import bounds, coeffs
mp.dps=96


def val(x):
    return mp.mpf(x.numerator)/x.denominator


def good(tests):
    return all(min(mp.eigsy(M,eigvals_only=True))>0 for M in tests)


def determinant_example(n):
    # Nonuniform ring with a different reversible leaf at each site. L(s)
    # is obtained directly by expanding the tilted generator determinant.
    u=[mp.mpf(4+i) for i in range(n)]
    w=[mp.mpf(2+i%2) for i in range(n)]
    r=[mp.mpf(i+1)/4 for i in range(n)]
    h=[mp.mpf(5+i) for i in range(n)]
    U,V=prod(u),prod(w)
    a=mp.log(U/V)/2
    def D(i,s):
        return u[i]+w[i-1]+s+r[i]*s/(h[i]+s)
    def discriminant(s):
        diag=[D(i,s) for i in range(n)]
        if n<=2:
            return prod(diag)-(sum(u[i]*w[i] for i in range(n)) if n==2 else 0)
        if n==3:
            return prod(diag)-sum(u[i]*w[i]*diag[(i+2)%3] for i in range(n))
        if n==4:
            edges=[x*y for x,y in zip(u,w)]
            return (prod(diag)+edges[0]*edges[2]+edges[1]*edges[3]
                  -sum(edges[i]*diag[(i+2)%4]*diag[(i+3)%4] for i in range(4)))
        raise ValueError
    def f(s):
        return mp.acosh(discriminant(s)/(2*mp.sqrt(U*V)))-a
    for s in (mp.mpf('0.02'),mp.mpf('1.23')):
        mat=mp.zeros(2*n)
        for i in range(n):
            j=(i+1)%n
            mat[i,i]+=s+u[i]+w[i-1]+r[i]
            mat[i,n+i]=-r[i]
            mat[n+i,i]=-h[i]
            mat[n+i,n+i]=s+h[i]
            t=mp.exp(f(s)) if i==n-1 else mp.one
            mat[i,j]-=u[i]*t
            mat[j,i]-=w[i]/t
        assert abs(mp.det(mat))<mp.mpf('1e-70')
    # First crossing by monotone bisection before the first critical point.
    left=mp.zero
    right=mp.mpf('0.01')
    step=mp.mpf('0.01')
    while discriminant(-right)>2*mp.sqrt(U*V):
        left=right
        right+=step
        assert right<4
    for _ in range(300):
        mid=(right+left)/2
        if discriminant(-mid)>2*mp.sqrt(U*V):
            left=mid
        else:
            right=mid
    assert abs(f(-left)+a)<mp.mpf('1e-39')
    return 2*a,f,left


def mixed():
    count=0
    worst=mp.zero
    for n in (1,2,3,4):
        A,f,edge=determinant_example(n)
        cumul=[mp.factorial(j)*(-1)**(j-1)*x for j,x in
               enumerate(mp.taylor(f,mp.zero,5)) if j]
        rates=[mp.mpf(x) for x in ('0.07','0.35','0.9','1.8','4.5')]
        clocks=[(s,mp.exp(-f(s))) for s in rates]
        for m,k in [(0,1),(1,0),(0,2),(2,0),(1,2),(0,5),(2,3),(3,1),(3,3),(4,2),(5,0)]:
            o=Observations(cumul[:m],clocks[:k])
            floor=o.infimum()
            assert 0<=floor<A and good(o.gram(A))
            assert good(o.gram(A,edge))
            if floor>0:
                assert not good(o.gram(floor*mp.mpf('.999999')))
            if (m,k)==(0,2):
                c=rates[1]/rates[0]
                x,y=f(rates[0]),f(rates[1])
                assert abs(floor-max(0,(y*y-c*x*x)/(c*x-y)))<mp.mpf('1e-72')
            B=(A+floor)/2
            N=4
            while N<2**30:
                try:
                    net=o.realize(B,N)
                    break
                except ValueError:
                    N*=2
            else:
                raise AssertionError("No successful realization")
            u,w,leaves=net
            assert u>w>0 and len(leaves)==(m+k)//2
            assert all(a>0 and b>0 for a,b in leaves)
            g=lambda s:exponent(s,N,net)
            errors=[abs(N*mp.log(u/w)-B)]
            errors.extend(abs(g(s)-f(s)) for s in rates[:k])
            for j,a in enumerate(mp.taylor(g,mp.zero,m)):
                if j:
                    actual=(-1)**(j-1)*mp.factorial(j)*a
                    errors.append(abs(actual-cumul[j-1])/(1+abs(cumul[j-1])))
            worst=max(worst,max(errors))
            count+=1
    print("Finite exact-data constructions checked numerically:",count)
    assert worst<mp.mpf('1e-55')
    print("All affinity/clock absolute errors and scaled cumulant errors below 1e-55.")


def rates():
    vals=[val(x)*mp.factorial(i+1) for i,x in enumerate(coeffs(10))]
    A=6*mp.log(3)
    for p in range(1,11):
        o=Observations(vals[:p])
        L=o.infimum()
        if p==1:
            assert L==0
        else:
            lo,hi=bounds(p)
            assert val(lo)<L<val(hi)
        assert good(o.gram(A,4,mp.mpf('0.25')))
    o=Observations([vals[0]])
    for b in (mp.mpf('5.99'),mp.mpf('6.01'),mp.mpf('7.99'),mp.mpf('8.01')):
        assert good(o.gram(b,4))==(b>6)
        assert good(o.gram(b,4,mp.mpf('0.25')))==(6<b<8)
    print('Homogeneous costs verified through ten moments, both edge intervals checked.')
    for q in (mp.mpf(1)/9,mp.mpf(1)/4,mp.mpf(4)/9):
        n=3
        u=((1+1/mp.sqrt(q))/2)**2
        w=((1/mp.sqrt(q)-1)/2)**2
        A=n*mp.log(u/w)
        g=lambda t:n*(mp.log(u/w)/2-mp.acosh((u+w-t)/(2*mp.sqrt(u*w))))
        v=[mp.factorial(j)*x for j,x in enumerate(mp.taylor(g,0,18)) if j]
        r=(1-mp.sqrt(1-q))/(1+mp.sqrt(1-q))
        assert abs(r-mp.tanh(A/(8*n))**2)<mp.mpf('1e-88')
        norm=[]
        for p in (6,10,14,18):
            gap=1-Observations(v[:p]).infimum()/A
            norm.append(gap/(p**mp.mpf('1.5')*r**p))
        assert min(norm)>0
        print('q =',mp.nstr(q,8),'scaled gaps p=6,10,14,18:',*[mp.nstr(z,8) for z in norm])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    mixed()
    rates()
