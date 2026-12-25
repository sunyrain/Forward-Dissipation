"""Independent numerical continuation of the first passage polynomial around the real branch.
The complex path knows only the matrix polynomial and the critical point. No eigenvector
replacement, spectral projector or first-passage law on the other sheet is used in tracking.
"""
from math import log, exp, gcd, comb
from pathlib import Path
import os
import csv
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[name]="1"
import numpy as np
from scipy.optimize import brentq

HERE=Path(__file__).resolve().parent
EPS=1.e-12


class Graph:
    def __init__(self,name,p,v,edges):
        self.name=name
        self.p=np.asarray(p,dtype=float)
        n=len(p)
        self.n=n; self.I=np.eye(n); self.ones=np.ones(n)
        self.v=v
        self.U,self.Q,self.D=np.zeros((3,n,n))
        self.adj=[[] for i in range(n)]
        for i,j,h,k in edges:
            b=k*self.p[i]/(self.p[j]*self.v**h)
            for src,dest,g,c in ((i,j,h,k),(j,i,-h,b)):
                (self.D,self.Q,self.U)[g+1][src,dest]+=c
                self.Q[src,src]-=c
                self.adj[src].append((dest,g))
        z={0:0}; stk=[0]; d=0
        while stk:
            i=stk.pop()
            for j,w in self.adj[i]:
                if j not in z:
                    z[j]=z[i]+w;stk.append(j)
                d=gcd(d,abs(z[i]+w-z[j]))
        assert d>0 and len(z)==n
        self.d=d
        self.code=np.array([z[i]%d for i in range(n)])
        self.landing=np.flatnonzero(self.U.sum(axis=0)>0)
        self.edge=self.psi(log(v)/2)
        assert self.edge<0

    def L(self,g):
        return exp(-g)*self.U+self.Q+exp(g)*self.D

    def psi(self,g):
        return float(np.linalg.eigvals(self.L(g)).real.max())

    def residue(self,K,s):
        return self.U+(self.Q-s*self.I+self.D@K)@K

    def solve(self,s,K,atol=2.e-14):
        for _ in range(50):
            err=self.residue(K,s)
            m=np.linalg.norm(err)
            if m < atol*(1+np.linalg.norm(self.U)+np.linalg.norm(self.D)*np.linalg.norm(K)**2):
                return K
            jac=np.kron(self.I,self.Q-s*self.I+self.D@K)+np.kron(K.T,self.D)
            delta=np.linalg.solve(jac,err.ravel(order='F'))
            K=K-delta.reshape(self.Q.shape,order='F')
        raise ArithmeticError((self.name,s,m))

    def natural(self,s):
        K=self.solve(s,np.zeros_like(self.Q))
        assert K.min()>-EPS and K.sum(axis=1).max()<=1.+1.e-8
        return K

    def track(self,radius,steps):
        K=self.natural(0.)
        line=self.edge*(1-np.geomspace(1.,radius,39))
        loop=self.edge*(1-radius*np.exp(2j*np.pi*np.arange(1,steps+1)/steps))
        ret=[]
        for it in range(2):
            for s in np.r_[line[1:],loop,line[-2::-1]]:
                K=self.solve(s,K)
            ret.append(K)
        return ret

    def phase_weights(self):
        K=self.natural(0.)
        np.testing.assert_allclose(K.sum(axis=1),1.,atol=3.e-12)
        self.alpha=np.linalg.solve(self.I-K.T+np.ones_like(K),self.ones)
        h=np.linalg.solve(self.L(log(self.v))+np.ones_like(K),self.ones)
        assert min(h)>0
        b=[]; C=[1.]
        for i in range(self.d):
            ind=self.code==i
            np.testing.assert_allclose(self.alpha[ind].sum(),1/self.d,atol=EPS)
            b.append(self.alpha[ind]@h[ind]*self.d)
        for k in range(1,self.d+1):
            C.append(self.v**k*np.mean(b/np.roll(b,-k)))
        self.b=np.array(b)
        return np.array(C)

    def other(self,s):
        # Independent formula at large s, using a Perron vector of the tilted generator.
        K=self.natural(s)
        g=brentq(lambda g:self.psi(g)-s,log(self.v),80.,xtol=2.e-13)
        r=self.v*np.exp(-g)
        eig,V=np.linalg.eig(K.T)
        ix=np.argmin(abs(eig-r))
        assert abs(eig[ix]/r-1)<1.e-6,(self.name,s,eig,r)
        ell=np.abs(V[:,ix].real)
        eig,V=np.linalg.eig(self.L(g))
        h=np.abs(V[:,np.argmax(eig.real)].real)
        hj=np.array([h*(self.code==j) for j in range(self.d)])
        lj=np.array([ell*(self.code==j) for j in range(self.d)])
        left=lj/np.sum(lj*hj,axis=1,keepdims=True)
        proj=hj.T@left
        return K@(self.I-proj)+exp(g)*hj.T@np.roll(left,-1,axis=0),proj


def pair(three=True,gap=1,leak=0.):
    # Construct the rational-rate networks from the old lower bound by traversing the word.
    word=['S','S','PS'] if three else ['PP','P']
    word=sum(([unit]+['P']*(gap-1) for unit in word),[])
    v=exp(sum(log(9/4) if t=='S' else log(2) for w in word for t in w)/len(word))
    nodes=sum(len(w) for w in word); p=[1.]+[0.]*(nodes-1); e=[]; i=0
    for w in word:
        for k,t in enumerate(w):
            j=(i+1)%nodes
            d=int(k+1==len(w))
            f,b=(1.5,2/3) if t=='S' else (2.,1.)
            e.append((i,j,d,f))
            val=p[i]*f/b/v**d
            if j:
                p[j]=val
            else:
                assert abs(val-1)<1.e-11
            if t=='S':
                e.extend(((i,len(p),0,.5),(len(p),j,d,3.)))
                p.append(p[i]*.25)
            i=j
    if leak:
        for i in range(len(p)):
            e.extend((i,j,0,leak*p[j]) for j in range(i))
    return Graph(f'cycle{len(word)}'+('_mixed' if leak else ''),p,v,e)


def examples():
    yield Graph('mark',[1.],3.,[(0,0,1,2.)])
    yield Graph('transient',[2.,4.,1.,1.5],3.7,
                [(0,0,1,1.8),(0,1,-1,.5),(1,2,1,.9),(0,3,0,.6),(3,3,1,1.8)])
    yield Graph('period1',[1.,.7,1.3,.9,1.],2.3,
                [(0,1,1,.8),(1,0,1,.7),(0,2,1,1.),(2,3,1,2.),(3,0,1,2.),(3,4,0,.75)])
    yield Graph('period2',[.8,1.,2.,1.5],4.,
                [(0,2,1,1.2),(2,0,1,1.1),(1,3,1,2.),(3,0,1,1.),(0,1,0,1.),(2,3,0,.9)])
    # identical copies with repeated, strictly subdominant modes
    yield Graph('clones',[1.]*6,2.2,
                [(i,j,1,1.) for i in range(6) for j in range(6) if i%2!=j%2])
    yield Graph('gated',[1.,.6,.8,1.1,1.8],2.5,
                [(0,1,1,1.9),(1,2,0,.8),(2,3,0,1.1),(3,4,0,.6),(4,0,1,.9)])
    for leak in (0.,.018):
        for three in (True,False):
            yield pair(three,1,leak)
    yield pair(True,2); yield pair(False,2)


def records(G,K,m,p):
    H=np.linalg.solve(G.I-(1-p)*K,p*K)
    out=[1.]
    x=G.ones
    for j in range(m):
        x=H@x
        out.append(G.alpha@x)
    return np.array(out)


def check_graph(G):
    C=G.phase_weights()
    K=G.natural(0.)
    first,second=G.track(.036,144)
    other,orig=G.track(.009,212)
    back=max(np.linalg.norm(second-K),np.linalg.norm(orig-K))
    repeat=np.linalg.norm(first-other)
    assert back<1.e-9 and repeat<1.e-8,(G.name,back,repeat)
    F=records(G,first,G.d,1.)
    return_error=max(abs(F/C-1))
    assert return_error<4.e-9,(G.name,F,C)
    a_error=0.; observed=[]
    for p in (.9,.38,.15):
        if abs((1-p)*G.v-1)<.03:
            continue
        D=records(G,first,G.d,p)
        den=sum(comb(G.d,k)*p**(G.d-k)*(1-p)**k*D[k] for k in range(G.d+1))
        ahat=np.log(D[-1]/den)/G.d
        a_error=max(a_error,abs(ahat-log(G.v)))
        assert abs(ahat-log(G.v))<1.e-8,(G.name,p,D,den,ahat)
        observed.append(float(D[1].real))
    return dict(model=G.name,n=G.n,landing=len(G.landing),recurrent=int(np.sum(G.alpha>EPS)),
        d=G.d,rankU=np.linalg.matrix_rank(G.U),A=log(G.v),critical=G.edge,
        log_C1=log(C[1]),log_Cd_over_d=log(C[-1])/G.d,back_error=back,
        path_difference=repeat,C_rel_error=return_error,thinned_A_error=a_error,
        pole_residual=abs(np.linalg.det(G.I-first/G.v)))


def check_high(G):
    rows=[]
    for s in (30.,300.,3000.,30000.):
        K,P=G.other(s)
        rel=np.linalg.norm(G.residue(K,s))/(1+np.linalg.norm(G.D)*np.linalg.norm(K)**2)
        assert rel<1.e-7,(G.name,s,rel)
        for p in (1.,.83,.4,.1):
            D=records(G,K,2,p)
            ratio=D[2]/D[1]
            # At large s the sign of the returning first transform separates full retention.
            estimated=ratio/(ratio-1.) if D[1]<0. else 1.
            rows.append(dict(model=G.name,s=s,eta=p,first=D[1],second=D[2],
                ratio=ratio,estimated=estimated,error=abs(p-estimated),
                residual=rel,projection=G.alpha@P@G.ones))
    return rows


def csvfile(name,rows):
    with (HERE/name).open('w',encoding='utf-8',newline='') as stream:
        wr=csv.DictWriter(stream,fieldnames=list(rows[0]),lineterminator='\n')
        wr.writeheader();wr.writerows(rows)


if __name__=='__main__':
    rows=[]; large=[]
    for graph in examples():
        row=check_graph(graph)
        print(graph.name,graph.d,'err %.2g, %.2g'%(row['C_rel_error'],row['thinned_A_error']))
        rows.append(row)
        large+=check_high(graph)
    csvfile('period-checks.csv',rows)
    csvfile('eta-wide.csv',large)
    worst=max(r['error'] for r in large if r['s']==30000.)
    print('eta max error at 30000 = %.4g'%worst)
    assert worst<1.e-3
    for h in (1,2,3,4):
        G,H=pair(True,h),pair(False,h)
        G.phase_weights();H.phase_weights()
        for s in (.01,.3,1.,5.):
            X,Y=records(G,G.natural(s),h+1,1.),records(H,H.natural(s),h+1,1.)
            np.testing.assert_allclose(X[:-1],Y[:-1],atol=3.e-11,rtol=1.e-10)
            assert abs(X[-1]-Y[-1])>1.e-12
    print('diluted cycles h = 1,2,3,4 checked')
