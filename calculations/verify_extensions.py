"""Additional checks of the mixture representation, three-bin reduction and bounds."""
from fractions import Fraction as F
import math
import numpy as np
from mpmath import mp
from cost import Observations
import certify_clock as safe
from sampling import simulate,analyze,turns,KL,joint_score,matrices,GRID,D,DELTA,SHIFTS
mp.dps=80
def H(s):
    return (5*(s+10)+4*mp.sqrt((s+4)*(s+16)))/82
def density(k):
    return 328*mp.sqrt((k-4)*(16-k))/(mp.pi*k*(25*(10-k)**2+16*(k-4)*(16-k)))
def transform(s):
    return (18/(s+10+mp.sqrt((s+4)*(s+16))))**3
def check_models():
    for t in (0,.125,1,4,16,64,1000):
        s=mp.mpf(t)
        wait=mp.quad(lambda k: k/(k+s)*density(k),[4,7,10,13,16])
        assert abs(H(s)*wait-1)<mp.mpf('1e-68')
        b=12*mp.log(3)
        f=3*mp.acosh(mp.cosh(b/6)/wait)-b/2
        assert abs(mp.exp(-f)/transform(s)-1)<mp.mpf('1e-68')
    # m exponentials -> m-1 positive residues in a star, then recover transform.
    for m in (2,3,5,7):
        rates=[mp.mpf(i*i) for i in range(1,m+1)]
        weights=[mp.mpf(i)/sum(range(1,m+1)) for i in range(1,m+1)]
        c=mp.fdot(rates,weights)
        def psi(s): return sum(w*k/(k+s) for k,w in zip(rates,weights))
        hs=[]; ds=[]
        for i,j in zip(rates,rates[1:]):
            lo,hi=i,j
            for _ in range(225):
                h=(lo+hi)/2
                if psi(-h)<0: lo=h
                else: hi=h
            hs.append(h)
            ds.append(-c/(h*mp.diff(psi,-h)))
        assert min(ds)>0
        for s in (mp.mpf('0.12'),1,10,99):
            assert abs(c/psi(s)-c-s-sum(d*s/(s+h) for d,h in zip(ds,hs)))<mp.mpf('1e-60')
    print('Four inverse stars and seven evaluations of the rate density and doubled-affinity period passed.')
    for rate in map(mp.mpf,['.25','.5','1','2','3','4','5','8','10','16','25','48']):
        x,u,v=mp.taylor(lambda z:transform(rate*(1-z)),0,2)
        alpha=-mp.log(x)
        d=u/x; e=v/x-d*d/2
        T=mp.mpf('0.5')+x*(u-v)/u**2-1/alpha
        assert e>0 and T>0
        explicit=max(0,d*d/e-2*alpha,mp.sqrt(alpha**2/4+alpha/T)-3*alpha/2)
        got=Observations(counts=[(rate,[x,u,v])]).infimum()
        assert abs(got-explicit)<mp.mpf('1e-66')
        for k in (2,3,7):
            mass=mp.taylor(lambda z:transform(rate*(1-z))**k,0,2)
            assert abs(Observations(counts=[(rate,mass)]).infimum()-k*got)<mp.mpf('1e-64')
        w=x-u+3*v
        if w>x:
            diff=mp.mpf('0.5')+x/(3*(w-x))-1/alpha-T
            assert abs(diff-x*(2*u-3*v)**2/(3*u*u*(w-x)))<mp.mpf('1e-68')
    print('Three-count formula checked at 12 rates. Grouping checked for 36 rate and multiplicity pairs.')

def check_statistics():
    k=8; a,b=F(1,10),F(2)
    moments=[(a**i+3*b**i)*math.prod(range(k,k+i))/(4*k**i) for i in (1,2,3)]
    m,s,t=moments
    v=s-m*m; z=t-3*m*s+2*m**3
    assert (m,v,z)==(F(61,40),F(3367,3200),F(4961,64000))
    assert 2*m*z<3*v*v
    counts=[round(10**6*sum(weight*math.comb(k+j-1,j)*(k/(k+x))**k*(x/(k+x))**j
                         for weight,x in ((F(1,4),a),(F(3,4),b)))) for j in range(3)]
    assert counts==[352179,223682,182436]
    decision=safe.from_counts(10**6,counts)
    assert decision['reject'] and decision['prefix']==3
    assert not safe.from_counts(10,[0,1])['reject']
    assert safe.from_counts(10**4,[3082,2923,1898,1054])['lower']==F(5363,5000)
    print('Positive-skewness Erlang mixture: exact cumulants and rational X upper rejection passed.')
    # Compare the rational result to an independent floating implementation.
    sim=simulate(2)
    scores,flags,_=analyze(sim)
    for row in range(2):
        for n in (1000,10000,100000):
            i=GRID.tolist().index(n)
            m=safe.prefix_length(n)
            counts=np.rint(n*sim[row,i,:m]).astype(int).tolist()
            r=safe.from_counts(n,counts)
            assert r['reject']==flags[row,i,1]
            assert abs(float(r['lower'])-scores[row,i,1])<=1.001/n
    rng=np.random.default_rng(99721)
    sample=turns(rng,10000)
    for n in (512,1000,10000):
        y=4*sample[:n]
        m=safe.prefix_length(n)
        z=np.array([np.exp(-y)*y**j/math.factorial(j) for j in range(m)])
        M=np.array([1]+[(j/math.e)**j/math.factorial(j) for j in range(1,m)])
        comb=z[0]-z[1]+3*z[2]
        log=np.log(comb[:,None]+SHIFTS).mean(0)
        w=np.max(np.exp(log+np.log(DELTA/(2*len(SHIFTS)))/n)-SHIFTS)
        L,U=KL(z.mean(1)[None,:],M,n,.025)
        xx,_=matrices(L,U)
        jj,_=joint_score(L[:,0],U[:,0],np.array([w]))
        out=safe.from_times(sample[:n],4)
        actual=float(out['lower'])
        assert abs(max(jj[0],xx.max())-actual)<=1.001/n
        # Same physical data in a different time unit.
        if n==512: assert out==safe.from_times(sample[:n]*16,'0.25')
    print('Six count and three time records agree to one grid step, including a rescaling check.')
    # Endpoint bound for the entire p0 interval.
    rng=np.random.default_rng(44)
    for _ in range(1000):
        L,U,w=np.sort(rng.uniform(1.e-5,.99999,3))
        x=np.linspace(L,U,251)
        t=.5+x/(3*(w-x))+1/np.log(x)
        assert np.max(t)<=max(t[0],t[-1])+1e-13
    print('1000 endpoint comparisons passed.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check_models()
    check_statistics()
