"""Numerical implementation of the finite-data cost in Theorem 1.

Use exact-device population statistics, passed as decimal strings or mpf.
This is a deterministic calculation. It does not estimate an entropy from
a noisy record. Increase mp.dps and check precision for clustered clocks.
"""
from mpmath import mp


def _poly(rates):
    a=[mp.one]
    for s in rates:
        a=[a[0]]+[a[i]+s*a[i-1] for i in range(1,len(a))]+[s*a[-1]]
    return a


def _matrix(a,shift):
    d=(len(a)+1-shift)//2
    return mp.matrix([[a[i+j+shift] for j in range(d)] for i in range(d)])


def _white(U,V):
    T=mp.cholesky(U)**-1
    K=T*V*T.T
    return (K+K.T)/2


def _eval(a,x):
    return mp.polyval(a[::-1],x)


def _functional(cumulant_count,groups,fun,taylor,edge=None):
    """Solve the partial fraction change of basis, with repeated nodes."""
    m=cumulant_count
    rates=[r for r,probs in groups for _ in probs]
    Q=_poly(rates)
    p=m+len(rates)
    rows=[[mp.zero]*j+Q for j in range(m)]
    y=[(-1)**(j-1)*taylor[j] for j in range(1,m+1)]
    for r,probs in groups:
        # phi(r*(1-z)) has the probabilities as its Taylor coefficients.
        def expand(z):
            return fun(-mp.log(_eval(probs,z)))/(r*(1-z))
        terms=mp.taylor(expand,mp.zero,len(probs)-1)
        rest=rates[:]
        for j,val in enumerate(terms):
            rest.remove(r)
            rows.append([mp.zero]*j+_poly(rest))
            y.append(val/r**j)
    if edge is not None:
        lam,mass=edge
        rows=[[a[0]]+[a[j]-lam*a[j-1] for j in range(1,len(a))]+[-lam*a[-1]]
              for a in rows]
        rows.append(Q)
        y.append(mass)
        p+=1
    rows=[a+[mp.zero]*(p-len(a)) for a in rows]
    return list(mp.lu_solve(mp.matrix(rows),mp.matrix(y)))


def _rule(a):
    """Gaussian or Radau rule with a positive atom at zero."""
    q,e=divmod(len(a),2)
    if not q:
        assert a[0]>0
        return [(mp.zero,a[0])]
    b=a[:]
    if not e:
        # Half the largest possible subtraction permitted by H_0.
        b[0]-=1/(2*(_matrix(a,0)**-1)[0,0])
    G=_matrix(b[e:],0)
    X=_matrix(b[e:],1)
    nodes,V=mp.eigsy(_white(G,X))
    if min(nodes)<=0:
        raise ValueError("No positive rule at these parameters")
    pos=[(x,b[e]*V[0,i]**2/x**e) for i,x in enumerate(nodes)]
    z=b[0] if e else a[0]-b[0]
    if e:
        z-=sum(w for _,w in pos)
    if z<=0:
        raise ValueError("The zero weight is nonpositive")
    return [(mp.zero,z)]+pos


class Observations:
    """Use population cumulants, (s,phi(s)) pairs and (r,[p0,p1,...]) counts.

    A group at r records consecutive Poisson tick probabilities from zero.
    A scalar clock is the special case with only p0. Use one group per rate.
    """
    def __init__(self,cumulants=(),clocks=(),counts=()):
        self.c=[mp.mpf(x) for x in cumulants]
        self.groups=([(mp.mpf(s),[mp.mpf(v)]) for s,v in clocks]+
                     [(mp.mpf(s),[mp.mpf(v) for v in a]) for s,a in counts])
        if any(not mp.isfinite(x) for x in self.c):
            raise ValueError("Cumulants must be finite")
        nodes=[s for s,_ in self.groups]
        if len(set(nodes))!=len(nodes) or any(not mp.isfinite(s) or s<=0 for s in nodes):
            raise ValueError("Use distinct positive rates for the groups")
        for _,probs in self.groups:
            if (not probs or any(not mp.isfinite(v) or v<=0 for v in probs)
                    or mp.fsum(probs)>=1):
                raise ValueError("Counts must be positive with sum below 1. Check precision.")
        self.rates=[r for r,probs in self.groups for _ in probs]
        self.m=m=len(self.c)
        self.p=m+len(self.rates)
        if self.p==0:
            raise ValueError("Supply at least one observation")
        self.coeff=[mp.zero]+[v*(-1)**i/mp.factorial(i+1) for i,v in enumerate(self.c)]
        self.Q=_poly(self.rates)

    def moments(self,fun,edge=None):
        t=mp.taylor(lambda s:fun(_eval(self.coeff,s)),mp.zero,self.m)
        return _functional(self.m,self.groups,fun,t,edge)

    def information(self,decay,ratio):
        """I_q in Theorem 4, for analysis only. No edge input to infimum()."""
        lam,q=mp.mpf(decay),mp.mpf(ratio)
        if not lam>0 or not 0<q<1:
            raise ValueError("Require decay>0 and 0<ratio<1")
        return mp.fsum(mp.atanh(mp.sqrt((1-q)/(1+q*s/lam)))
                       for s in [mp.zero]*self.m+self.rates)

    def infimum(self):
        """Formula (5). Raise ValueError for a non-positive-definite input."""
        u=self.moments(lambda x:x)
        v=self.moments(lambda x:-x*x)
        ratios=[mp.zero]
        for e in range(min(2,self.p)):
            T=_white(_matrix(u,e),_matrix(v,e))
            ratios.append(max(mp.eigsy(T,eigvals_only=True)))
        return max(ratios)

    def gram(self,B,decay=None,ratio=1):
        """Return the two positivity tests for a trial affinity B.
        With a decay rate, use the truncated Hausdorff conditions on
        [0,ratio/decay] for the augmented functional. Both must be positive definite.
        """
        B=mp.mpf(B)
        if B<=0:
            raise ValueError("B must be positive")
        g=lambda x:x*(B+x)
        if decay is None:
            y=self.moments(g)
            return [_matrix(y,e) for e in range(min(2,self.p))]
        lam=mp.mpf(decay)
        if lam<=0 or not 0<mp.mpf(ratio)<=1:
            raise ValueError("Require decay>0 and 0<ratio<=1")
        R=mp.mpf(ratio)/lam
        y=self.moments(g,(lam,B*B/(4*lam)))
        z=[R*u-v for u,v in zip(y,y[1:])]
        if self.p%2:
            return [_matrix(y,1),_matrix(z,0)]      # x and R-x
        return [_matrix(y,0),_matrix(z,1)]          # 1 and x(R-x)

    def realize(self,B,N):
        """Theorem 1 for sufficiently large N. Return forward, backward,
        and a list of (outbound, return) rates for each identical star.
        Increase N if strict positivity has not yet been reached.
        """
        if not isinstance(N,int) or N<1:
            raise ValueError("N is the positive integer ring length")
        B=mp.mpf(B)
        if B<=0:
            raise ValueError("B must be positive")
        def h(x):
            return 2*mp.sinh(x/(2*N))**2+mp.tanh(B/(2*N))*mp.sinh(x/N)
        moments=self.moments(h)
        for e in range(min(2,self.p)):
            mp.cholesky(_matrix(moments,e))
        data=_rule(moments)
        c=1/data[0][1]
        leaves=[(c*w*_eval(self.Q,x)/x,1/x) for x,w in data[1:]]
        return c/(1+mp.exp(-B/N)),c/(1+mp.exp(B/N)),leaves


def exponent(s,N,network):
    """Laplace exponent of the homogeneous realization returned by realize."""
    u,w,leaves=network
    D=s+u+w+sum(r*s/(s+h) for r,h in leaves)
    return N*(mp.acosh(D/(2*mp.sqrt(u*w)))-mp.log(u/w)/2)
