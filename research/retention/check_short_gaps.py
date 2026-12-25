"""Tail and finite-frequency covariance identities. New fixed sign test uses no simulation calibration."""
import os
for k in ('MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
from pathlib import Path
import numpy as np
import sympy as sp
import csv

HERE=Path(__file__).resolve().parent


WORDS = ((0,0,0,0,1), (2,3))


def transforms(s):
    # x = [z] and y = [X] in the notation on page 1.
    t=s+2.5
    x=4/(t+np.sqrt(t*t-4))
    y=2.5*x*(x+1)/(x+4)
    return np.array([y,x*y,x*x,x])


def verify():
    a,y=sp.symbols('a y')
    for d in (2,5):
        z=a*y
        P=sum(d*z**(i+j)*a**((-i-j-2)%d) for i in range(d) for j in range(d))
        P-=sum(a**i for i in range(d))*sum(z**j for j in range(d))**2
        Q=sp.cancel(P/(1-a)/(1-z)**2)
        if d==2:
            assert Q==1
        else:
            assert sp.expand(Q.subs(a,1)-5*(2*y**6+6*y**5+10*y**4+10*y**3-2*y-1))==0
            C=sp.Poly(Q.subs(y,sp.Rational(5,12)),a)
            assert all(k<0 for k in C.all_coeffs()[-4:]) and all(k>0 for k in C.all_coeffs()[:-4])
            assert C.eval(1)==-sp.Rational(5395135,1492992)
            print('Q5 at y=5/12, increasing powers',list(reversed(C.all_coeffs())),flush=True)
            print('positive threshold in y',sp.nroots(Q.subs(a,1)),flush=True)
        for p in (.025,.19,.5,.714,.99,1.):
            for s in (.13,1.,1.75,3.,10.,100.):
                mean,c1,c2=actual(d,p,s)
                x=transforms(s)[3]; yy=transforms(s)[0] if d==5 else x
                b=1-p; v=b*yy
                justified=(1-x)**2*p**3*yy**2*float(Q.subs({a:b,y:yy}))/(d**2*(1-x*v**d)**2*sum(b**i for i in range(d)))
                assert abs(c2-justified)<1.e-14
                if s==1.75:
                    assert c2>=p**3/128-1.e-14 if d==2 else c2<=-p**3/2880+1.e-14
    rng=np.random.default_rng(8820)
    for d in range(2,20):
        for eta in (.003,.04,.33,.67,.999,1.):
            v=rng.uniform(.1,1.,size=d);v/=v.mean()
            T=np.roll(np.eye(d),1,axis=1);P=eta*T@np.linalg.inv(np.eye(d)-(1-eta)*T)
            w=np.fft.fft(v)/d
            omega=np.exp(2j*np.pi*np.arange(1,d)/d)
            rho=eta*omega/(1-(1-eta)*omega)
            np.testing.assert_allclose(2*(abs(rho)**2-rho.real)/abs(1-rho)**2,eta,atol=1.e-14,rtol=0.)
            q=T.copy()
            for k in range(1,2*d):
                assert abs(v@q@v/d-1-np.sum(abs(w[1:])**2*omega*rho**(k-1)))<1.e-12
                q=q@P
    print('All sign identities and 108 general profiles checked.',flush=True)


def actual(d,p,s):
    seq=np.array(WORDS[0 if d==5 else 1])
    T=np.roll(np.eye(d),1,axis=1)
    K=transforms(s)[seq,None]*T
    H=p*K@np.linalg.inv(np.eye(d)-(1-p)*K)
    P=p*T@np.linalg.inv(np.eye(d)-(1-p)*T)
    z=H.sum()/d
    return z,(H@H).sum()/d-z*z,(H@P@H).sum()/d-z*z


def asym(d,p):
    a=1-p
    return -1/(d-1)**2,(d*a**(d-2)/sum(a**i for i in range(d))-1)/(d-1)**2


def tables():
    rows=[]
    for d in (2,5):
        for p in (1.,.99,.95,.90,.80,.5,.20,.05):
            r1,r2=asym(d,p)
            for s in (1.,1.75,5.,50.,500.,5000.,50000.):
                z,c1,c2=actual(d,p,s)
                rows.append(dict(d=d,eta=p,s=s,mean=z,cov1=c1,cov2=c2,
                    ratio1=c1/z**2,ratio2=c2/z**2,target1=r1,target2=r2))
    with (HERE/'short-exact.csv').open('w',encoding='utf8',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


if __name__=='__main__':
    verify()
    tables()
