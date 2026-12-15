"""Independent checks for repeated clock rates and the sharp recovery theorem."""
from math import prod, comb
from mpmath import mp
from cost import Observations, exponent
from verify import determinant_example, good


def phi(s):
    # Positive-axis stable form of the three-state example.
    return (18/(s+10+mp.sqrt((s+4)*(s+16))))**3


def ticks(f,r,m):
    return mp.taylor(lambda z:mp.exp(-f(r*(1-z))),mp.zero,m-1)


def direct(probs,r):
    """Single-counter formula. No numerical differentiation or linear solve."""
    p=len(probs)
    # f=-log(P), so P'=-P*f'.  All series use the tick variable z.
    f=[-mp.log(probs[0])]
    for j in range(1,p):
        f.append(-(j*probs[j]+mp.fsum(i*f[i]*probs[j-i] for i in range(1,j)))
                 /(j*probs[0]))
    m=[-mp.fsum(f[i]*f[j-i] for i in range(j+1)) for j in range(p)]
    def coordinates(h):
        d=[mp.fsum(h[:i+1])/r for i in range(p)]
        return [mp.fsum((-1)**i*comb(p-1-j,i)*d[i+j] for i in range(p-j))/r**j
                for j in range(p)]
    return coordinates(f),coordinates(m)


def mixed_counts():
    worst=mp.zero
    cases=0
    for n in range(1,5):
        A,f,lam=determinant_example(n)
        rs=[mp.mpf('0.42'),mp.mpf('2'),mp.mpf('3.4')]
        cs=[(-1)**(j-1)*mp.factorial(j)*x for j,x in
            enumerate(mp.taylor(f,0,3)) if j]
        pr=[ticks(f,r,7) for r in rs]
        for m,h,k,l in [(0,2,0,0),(0,5,0,0),(2,1,3,0),(1,2,3,1),
                        (0,4,2,2),(3,0,3,2),(0,0,0,7)]:
            groups=[(r,row[:k0]) for r,row,k0 in zip(rs,pr,(h,k,l)) if k0]
            o=Observations(cumulants=cs[:m],counts=groups)
            lo=o.infimum()
            assert 0<=lo<A and good(o.gram(A)) and good(o.gram(A,lam))
            if o.p==2:
                a=-mp.log(pr[0][0])
                b=pr[0][1]/pr[0][0]
                assert abs(lo-max(0,a*(2*b-a)/(a-b)))<mp.mpf('1e-90')
            B=(A+lo)/2
            N=n
            while N<2**40:
                try:
                    net=o.realize(B,N)
                    break
                except ValueError:
                    N*=2
            else:
                raise AssertionError('Step budget exhausted')
            u,w,leaves=net
            assert u>w>0 and len(leaves)==o.p//2 and all(x>0 and y>0 for x,y in leaves)
            g=lambda s:exponent(s,N,net)
            err=[abs(N*mp.log(u/w)-B)]
            for r,row in groups:
                err.extend(abs(a-b) for a,b in zip(ticks(g,r,len(row)),row))
            for j,v in enumerate(mp.taylor(g,mp.zero,m)):
                if j:
                    err.append(abs((-1)**(j-1)*mp.factorial(j)*v-cs[j-1])/(1+abs(cs[j-1])))
            worst=max(worst,max(err))
            cases+=1
    print('Mixed data with repeated positive rates:',cases,'constructions.')
    assert worst<mp.mpf('1e-65'),worst
    print('All checked errors below 1e-65.')


def spectral():
    # Independent integration of BOTH measures. u=9, w=1, n=3.
    # x below is the original coordinate, before normalization by R.
    f=lambda s:-mp.log(phi(s))
    A=6*mp.log(3)
    S=mp.mpf(1)/16
    R=mp.mpf(1)/4
    rates=[mp.one,mp.mpf(6),mp.mpf(6)]
    cs=[(-1)**(j-1)*mp.factorial(j)*x for j,x in enumerate(mp.taylor(f,0,2)) if j]
    o=Observations(cs,clocks=[(1,phi(1))],counts=[(6,ticks(f,mp.mpf(6),2))])
    v=o.moments(lambda x:x)
    a=o.moments(lambda x:x*(x+A))
    def j1(x):
        return 3*mp.acos(min(1,max(-1,(10-1/x)/6)))/mp.pi
    def j2(x):
        return 18*mp.acosh(max(1,(1/x-10)/6))
    for j in range(o.p):
        def g(x):
            return x**j/prod(1+s*x for s in rates)
        e1=3*mp.quad(g,[0,S])+mp.quad(lambda x:g(x)*j1(x),[S,R])
        e2=mp.quad(lambda x:g(x)*j2(x),[0,S])
        assert max(abs(v[j]-e1),abs(a[j]-e2))<mp.mpf('1e-45')
    # Compare the single symmetric realization with the parity implementation.
    def M(u):
        return mp.matrix([[u[(i+j)//2] if (i+j)%2==0 else 0 for i in range(o.p)]
                          for j in range(o.p)])
    W=mp.cholesky(M(v))**-1
    lam=min(mp.eigsy(W*M(a)*W.T,eigvals_only=True))
    assert abs(max(0,A-lam)-o.infimum())<mp.mpf('1e-45')
    print('Integrated both spectral measures and checked the folded matrix independently.')


def products():
    # Algebra and split used in the uniform bound. Include all-fast clocks.
    for q in map(mp.mpf,('0.05','0.25','0.94')):
        for rates in ([0]*11,[0,1,5,80,300,10**6],list(range(200,300))):
            L=[mp.sqrt(1+q*c) for c in rates]
            end=0
            while mp.fsum(1/h for h in L[:end])<1 and end<len(L):
                end+=1
            if mp.fsum(1/h for h in L)<1:
                continue
            for t in [mp.mpf(i)/80 for i in range(-79,80)]+[1-mp.mpf('1e-20'),1/mp.sqrt(q)]:
                b=mp.sqrt(t*t-1)
                W=lambda H,sign:prod(h*t+sign*b for h in H)
                X,Y=L[:end],L[end:]
                num=(W(X,1)-W(X,-1))/(2*b)*(W(Y,1)+W(Y,-1))/2
                D=mp.sqrt(prod(1+c*q*t*t for c in rates))
                assert abs(W(L,1)*W(L,-1)/D**2-1)<mp.mpf('1e-46')
                if t<1:
                    assert abs(num)/D<=4+mp.mpf('1e-45')
                else:
                    f=lambda a:mp.fsum(mp.atanh(b/(t*h)) for h in a)
                    check=mp.sinh(f(X))*mp.cosh(f(Y))/b
                    assert abs(num/D/check-1)<mp.mpf('1e-45')
    print('Verified the polynomial product and its normalization, including fast clocks.')


def table(digits):
    mp.dps=digits
    A=6*mp.log(3)
    ps=mp.taylor(lambda z:phi(4*(1-z)),mp.zero,31)
    rows=[]
    for p in (2,4,8,16,32):
        for mode in (0,2,3):
            if mode:
                o=Observations(clocks=[(s,phi(s)) for s in (4*i**mode for i in range(1,p+1))])
            else:
                o=Observations(counts=[(4,ps[:p])])
            if mode==0:
                for u,v in zip(direct(ps[:p],mp.mpf(4)),
                               [o.moments(lambda x:x),o.moments(lambda x:-x*x)]):
                    assert all(abs(a-b)<mp.mpf("1e-80")*(1+abs(b)) for a,b in zip(u,v))
            err=1-o.infimum()/A
            info=o.information(4,mp.mpf(1)/4)
            assert 0<err<1
            rows.append((p,mode,err,info))
    return rows


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    mp.dps=110
    mixed_counts()
    mp.dps=62
    spectral()
    products()
    low=table(130)
    high=table(185)
    print('p, scheme (0=counts at 4, j=zero ticks at rates 4*i^j), relative gap, I_q')
    for (p,j,v,I),(_,_,z,_) in zip(low,high):
        assert abs(v/z-1)<mp.mpf('1e-26'),(p,j,mp.nstr(v/z-1,8))
        print(p,j,mp.nstr(z,11),mp.nstr(I,11))
    print('Single-counter binomial formula and direct series checked through order 32.')
    print('130- and 185-digit evaluations agree within relative tolerance 1e-26.')
