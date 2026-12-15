"""Figure 2. Fixed design, independent finite-model trajectories.
The Monte Carlo path uses ordinary floating point. Certificates use certify_clock.py.
"""
from pathlib import Path
import math
from math import comb
import numpy as np
from scipy.special import xlogy
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator

SEED=5170441
SHIFTS=np.array([1.,4.,16.])
REPS=256
GRID=np.array(sorted({round(2**(j/2)) for j in range(18,37)}|{1000,10000,100000}),int)
TRUE=6*math.log(3)
DELTA=0.05
RATE=4
D=5
NAMES=["count_H","count_KL","count_contrast","time_KL","time_joint"]
ROOT=Path(__file__).resolve().parent
OUT=ROOT.parent/'figures' if (ROOT.parent/'paper.tex').is_file() else ROOT/'figures'

def turns(rng,n):
    # For three required successes, every reverse step adds another
    # required success. Successive negative-binomial draws exhaust the debt.
    m=rng.negative_binomial(3,.9,size=n)
    k=3+2*m
    idx=np.flatnonzero(m)
    while idx.size:
        m[idx]=rng.negative_binomial(m[idx],.9)
        k[idx]+=2*m[idx]
        idx=idx[m[idx]!=0]
    return rng.gamma(k,.1)

def simulate(reps=REPS):
    rng=np.random.default_rng(SEED)
    sims=[]
    for _ in range(reps):
        y=RATE*turns(rng,GRID[-1])
        counts=rng.poisson(y)
        def avg(u):
            # block sums reduce summation error in long streams
            return np.cumsum(np.add.reduceat(u,np.r_[0,GRID[:-1]]))/GRID
        obs=np.stack([avg(counts==j) for j in range(D)],-1)
        g=[np.exp(-y)]
        for j in range(1,D): g.append(g[-1]*y/j)
        means=np.stack([avg(a) for a in g],-1)
        log=np.stack([avg(np.log(s+g[0]-g[1]+3*g[2])) for s in SHIFTS],-1)
        sims.append(np.c_[obs,means,log])
    return np.array(sims)

def KL(box,M,n,delta):
    t=np.clip(box/M,0,1)
    b=int(n).bit_length()-1
    j=np.arange(len(M))
    k=np.log(2.*(b+1)*(b+2)*(j+1)*(j+2)/delta)/(1<<b)
    const=xlogy(t,t)+xlogy(1-t,1-t)
    l=np.zeros_like(t); u=np.ones_like(t)
    a=t.copy(); c=t.copy()
    for _ in range(50):
        x=(l+a)*.5; y=(u+c)*.5
        ox=const-xlogy(t,x)-xlogy(1-t,1-x)>k
        oy=const-xlogy(t,y)-xlogy(1-t,1-y)>k
        l,a=np.where(ox,x,l),np.where(ox,a,x)
        u,c=np.where(oy,y,u),np.where(oy,c,y)
    return l*M,u*M

def matrices(l,h):
    # Interval version of the operations in confidence.py, over many streams.
    n,m=l.shape
    box=list(zip(l.T,h.T))
    def prod(A,B):
        c=np.stack([a*b for a in A for b in B])
        return c.min(0),c.max(0)
    def scale(A,c):
        return (A[0]*c,A[1]*c) if c>=0 else (A[1]*c,A[0]*c)
    def plus(terms):
        return tuple(sum(z) for z in zip(*terms))
    inv=(1/h[:,0],1/l[:,0])
    f=[(-np.log(h[:,0]),-np.log(l[:,0]))]
    for j in range(1,m):
        s=plus([box[j]]+[scale(prod(f[i],box[j-i]),i/j) for i in range(1,j)])
        f.append(scale(prod(s,inv),-1))
    neg=[scale(plus([prod(f[i],f[j-i]) for i in range(j+1)]),-1) for j in range(m)]
    def build(coef,k,sign):
        d=[plus(coef[:j+1]) for j in range(k)]
        t=[plus([scale(d[j+i],(-1)**i*comb(k-j-1,i)) for i in range(k-j)]) for j in range(k)]
        A=np.zeros((n,k,k)); E=np.zeros_like(A)
        for i in range(k):
            for j in range(i%2,k,2):
                a,b=t[(i+j)//2]
                A[:,i,j]=(a+b)*.5
                E[:,i,j]=(b-a)*.5
        A[:,np.arange(k),np.arange(k)]+=sign*E.sum(2)
        return A
    alpha=-np.log(l[:,0]); d=l[:,1]/h[:,0]
    two=d**2/np.where(alpha>d,alpha-d,np.inf)+d-alpha
    values=[np.where(d<alpha,np.maximum(0,two),0)]
    rejects=np.zeros(n,bool)
    for k in range(1,m+1):
        X,Y=build(f,k,1),build(neg,k,-1)
        b=np.linalg.eigvalsh(X)[:,0]>0
        rejects|=~b
        vals=np.zeros(n)
        if b.any():
            L=np.linalg.inv(np.linalg.cholesky(X[b]))
            vals[b]=np.linalg.eigvalsh(L@Y[b]@L.swapaxes(1,2))[:,-1]
        values.append(vals)
    return np.array(values).T,rejects

def joint_score(l,u,w):
    ok=(l>0)&(u<w)&(w<=1)
    x=np.stack([l[ok],u[ok]])
    a=-np.log(x)
    t=(.5+x/(3*(w[ok]-x))-1/a).max(axis=0)
    rej=np.zeros(len(l),bool)
    rej[ok]=t<=0
    out=np.zeros(len(l))
    out[ok]=np.maximum(0,(np.sqrt(.25*a*a+a/np.where(t>0,t,np.inf))-1.5*a).min(axis=0))
    return out,rej

def count_score(X,n):
    # Scalar test from Section 18, separately calibrated.
    y=20*np.expm1(X[:,0]*np.log(79/80)+X[:,1]*np.log(21/20)+np.log(DELTA/2)/n)
    lo=np.zeros(len(y)); hi=np.full_like(y,n)
    for _ in range(48):
        B=(lo+hi)/2
        l=np.full_like(y,.5); u=np.full_like(y,3.)
        for _ in range(42):
            a=(l+u)/2
            H=a*(B+a)/(B+2*a)
            hp=.5*(1+(B/(B+2*a))**2)
            take=(H-.25)<hp
            l,u=np.where(take,a,l),np.where(take,u,a)
        G=np.exp(-a)*(H-.25)
        lo,hi=np.where(G<y,B,lo),np.where(G<y,hi,B)
    return lo

def analyze(sim):
    bands=[];rejects=[];winner=[]
    for i,n in enumerate(GRID):
        b=int(n).bit_length()-1
        m=1+math.isqrt(b)
        X=sim[:,i,:m]
        Y=sim[:,i,D:D+m]
        ms=np.array([1.]+[(j/math.e)**j/math.factorial(j) for j in range(1,m)])
        eps=np.sqrt(np.log(4.*int(n)**2*m/DELTA)/(2*n))
        boxes=[(np.maximum(0,X-eps),np.minimum(1,X+eps)),KL(X,np.ones(m),n,DELTA),
               KL(X,np.ones(m),n,DELTA/2),KL(Y,ms,n,DELTA),KL(Y,ms,n,DELTA/2)]
        for j,(l,h) in enumerate(boxes):
            if j==0: estimates=[]; flags=[]
            live=l[:,0]>0
            l[~live,0]=1.e-5
            v,f=matrices(l,h)
            if j==2:
                v=np.c_[np.where(live[:,None],v,0),count_score(X,n)]
                f=f&live
                live=np.ones(len(X),bool)
            if j==4:
                w=np.max(np.exp(sim[:,i,2*D:]+np.log(DELTA/(2*len(SHIFTS)))/n)-SHIFTS,axis=1)
                wv,wf=joint_score(l[:,0],h[:,0],w)
                v=np.c_[v,wv]
                f|=wf
                labels=np.array([2]+list(range(1,m+1))+[3])
                winner.append(np.where(live&(v.max(1)>0),labels[v.argmax(1)],0))
            flags.append(f&live)
            estimates.append(np.where(live,np.minimum(n,np.floor(v.max(1)*n)/n),0))
        bands.append(np.array(estimates).T)
        rejects.append(np.array(flags).T)
    return np.stack(bands,1),np.stack(rejects,1),np.stack(winner,1)

def summary(sim,vals,flags,which):
    assert np.all(np.isfinite(vals))
    last=(vals[:,:,-1]>4.8)
    crosses=last.any(1)
    when=np.where(crosses,GRID[last.argmax(1)],np.inf)
    print('Independent streams %d, seed %d, largest sample %d.'%(len(sim),SEED,GRID[-1]))
    print('H=Hoeffding, KL=epoch KL. Columns after medians: joint q10 and q90, number above 4.8, number won by p=3.')
    print('n',' '.join(NAMES),'q10 q90 above won3')
    for i,n in enumerate(GRID):
        row=np.r_[np.median(vals[:,i,:],axis=0),np.quantile(vals[:,i,-1],[.10,.90])]
        print(int(n),' '.join('%.5f'%x for x in row),last[:,i].sum(),(which[:,i]==3).sum())
    print('First crossing on grid, quartiles incl. right-censored as infinity:',np.quantile(when,[.25,.5,.75],method='inverted_cdf'))
    print('Ever above population TUR:',(vals>4.8).any(1).sum(0))
    print('Ever above true cost:',(vals>TRUE).any(1).sum(0))
    print('Ever rejected:',flags.any(1).sum(0))

def pilot_rate(times):
    # Match the equality condition 3 p2 = 2 p1 on independent pilot data.
    def sign(r):
        u=r*times
        return (np.exp(-(u-u.min()))*u*(1.5*u-2)).sum()
    l=0.
    h=1/times.mean()
    while sign(h)<0:
        h*=2
    for _ in range(48):
        x=(l+h)/2
        if sign(x)<0: l=x
        else: h=x
    return (l+h)/2
# A separate panel. Rates are separate, preassigned procedures.
TEST_RATES=np.array([1.,2.,3.,3.5,4.,4.5,5.,6.,8.])
def sensitivity():
    n=100000
    rng=np.random.default_rng(100039)
    b=n.bit_length()-1
    m=1+math.isqrt(b)
    ms=np.array([1.]+[(j/math.e)**j/math.factorial(j) for j in range(1,m)])
    data=[]; pilot=[]
    for _ in range(REPS):
        t=turns(rng,n)
        row=[]
        star=pilot_rate(t[:512])
        pilot.append(star)
        for j,rate in enumerate([*TEST_RATES,star]):
            if j==len(TEST_RATES): t=t[512:]
            y=rate*t
            g=[np.exp(-y)]
            for j in range(1,m): g.append(g[-1]*y/j)
            z=g[0]-g[1]+3*g[2]
            row.append([p.mean() for p in g]+[np.log(c+z).mean() for c in SHIFTS])
        data.append(row)
    data=np.array(data)
    x=[]
    for j,r in enumerate([*TEST_RATES,None]):
        if r is None: n-=512
        l,h=KL(data[:,j,:m],ms,n,DELTA/2)
        v,f=matrices(l,h)
        w=np.max(np.exp(data[:,j,m:]+np.log(DELTA/(2*len(SHIFTS)))/n)-SHIFTS,axis=1)
        val,reject=joint_score(l[:,0],h[:,0],w)
        x.append(np.floor(n*np.maximum(val,v.max(1)))/n)
    mat=np.stack(x,axis=1)
    print('Sensitivity at n=100000: rate, p10, median, p90, number above 4.8')
    for r,z in zip(TEST_RATES,x):
        print('%.1f'%r,' '.join('%.5f'%v for v in np.quantile(z,[.1,.5,.9])),(z>4.8).sum())
    print('Pilot rule (512 held out, 99488 retained):', ' '.join('%.5f'%v for v in np.quantile(x[-1],[.1,.5,.9])), (x[-1]>4.8).sum())
    print('Rates from pilots:', ' '.join('%.5f'%v for v in np.quantile(pilot,[.1,.5,.9])))
    return mat

def draw(vals,rates):
    OUT.mkdir(exist_ok=True)
    ink='#142F3D';green='#00695D';red='#B34821';blue='#32699A';gray='#647685'
    mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8.2,
        'axes.linewidth':.65,'mathtext.fontset':'dejavusans','pdf.fonttype':42,
        'axes.labelcolor':ink,'text.color':ink,'axes.edgecolor':'#8EA0A9',
        'xtick.color':ink,'ytick.color':ink})
    fig,(a,b)=plt.subplots(1,2,figsize=(7.5,3.13),gridspec_kw={'width_ratios':[1.23,1]})
    fig.subplots_adjust(left=.069,right=.985,wspace=.165,bottom=.185,top=.855)
    for ax in (a,b):
        ax.spines[['top','right']].set_visible(False)
        ax.set_ylim(0,7.0);ax.set_yticks([0,2,4,6])
        ax.tick_params(length=3,pad=3)
        ax.set_axisbelow(True)
        ax.yaxis.grid(True,lw=.45,color='#E2E9EB')
        ax.axhline(TRUE,ls='-',lw=.72,color='#778D91')
        ax.axhline(4.8,ls=(0,(4,2.8)),lw=.88,color=red)
    a.set_title('a   Lower limits over time',loc='left',weight='bold',fontsize=9.5,pad=10)
    b.set_title('b   Choice of rate at 100,000 turns',loc='left',weight='bold',fontsize=9.5,pad=10)
    a.set_xscale('log');a.set_xlim(450,320000)
    a.set_xticks([1e3,1e4,1e5]);a.xaxis.set_minor_locator(NullLocator())
    a.set_xlabel('Independent turns');a.set_ylabel('Lower limit on affinity')
    a.text(570,6.69,'True affinity  6.59',fontsize=7.3,va='bottom')
    a.text(570,4.91,'Population TUR  4.8',fontsize=7.4,va='bottom',color=red)
    violet='#704287'
    labs=['Counts, Hoeffding','Counts, KL','Counts, contrast','Times, KL','Times, joint']
    low,med,high=np.quantile(vals,[.10,.50,.90],axis=0)
    a.fill_between(GRID,low[:,-1],high[:,-1],color='#BCDCD4',lw=0,zorder=2)
    for j,(c,ls) in enumerate([(gray,(0,(2,1.8))),(blue,(0,(5,1.7))),(violet,'-'),(red,'-'),(green,'-')]):
        a.plot(GRID,med[:,j],ls=ls,color=c,lw=1.6 if j==4 else 1.23,zorder=3+j,label=labs[j])
    a.text(300000,5.86,'Times, joint',ha='right',color=green,fontsize=7.6,weight='bold')
    a.text(293000,3.55,'Counts, contrast',ha='right',color=violet,fontsize=7.2)
    a.text(9800,2.045,'Times, KL',ha='left',color=red,fontsize=7.25)
    a.annotate('Counts, KL',xy=(135000,2.65),xytext=(310000,1.07),ha='right',fontsize=7.35,
               color=blue,arrowprops=dict(arrowstyle='-',color=blue,lw=.67))
    a.text(9400,.13,'Counts, Hoeffding',ha='left',fontsize=7.35,color=gray)
    idx=np.where(med[:,-1]>4.8)[0][0]
    a.scatter([GRID[idx]],[med[idx,-1]],s=20,color=green,edgecolor='white',linewidths=.6,zorder=8)
    a.annotate('32,768',xy=(GRID[idx],med[idx,-1]),xytext=(14500,5.66),ha='center',fontsize=7.2,
               color=green,arrowprops=dict(arrowstyle='-',color=green,lw=.65))
    b.set_xlim(.4,10.1);b.set_xticks([1,2,3,4,5,6,8,9.35],['1','2','3','4','5','6','8','Pilot'])
    b.set_xlabel('Clock rate $r$ or held-out selection')
    b.axvspan(8.62,10.08,color='#F0F5F5',lw=0,zorder=-3)
    lo,md,hi=np.quantile(rates,[.10,.50,.90],axis=0)
    b.plot(TEST_RATES,md[:-1],lw=.8,color='#90B7B1',zorder=2)
    for x,index,c in [(TEST_RATES,slice(None,-1),green),([9.35],slice(-1,None),blue)]:
        b.errorbar(x,md[index],np.stack([md-lo,hi-md])[:,index],fmt='o',lw=1.2,
                   markeredgewidth=.85,ms=3.4,capsize=2,color=c,zorder=5)
    b.text(9.3,5.83,'5.41',fontsize=7.4,color=blue,ha='center',weight='bold')
    b.text(4.,5.53,'5.12',fontsize=7.4,color=green,ha='center',weight='bold')
    b.text(1.95,3.15,'2.75',fontsize=7.25,color=green,ha='center')
    b.text(8.,1.13,'1.77',fontsize=7.25,color=green,ha='center')
    fig.savefig(OUT/'sampling.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)

if __name__=='__main__':
    sim=simulate()
    v,f,w=analyze(sim)
    summary(sim,v,f,w)
    rates=sensitivity()
    draw(v,rates)
