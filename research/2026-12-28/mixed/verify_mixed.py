"""Exact checks for A two-thirds recovery law for two locally regular families.

The reflected matching is symbolic in frequency. A separate computation
solves the original pencil determinant and projection through cubic order.
Run with Python and SymPy. No external data are needed.
"""
import sympy as S
from fractions import Fraction as Q

N = 3


class Jet:
    """Rational truncated Taylor series at zero, through degree N."""
    def __init__(self, value):
        if isinstance(value, Jet):
            self.c = value.c
        elif isinstance(value, (tuple, list)):
            self.c = tuple(Q(v) for v in value) + (Q(0),) * (N+1-len(value))
        else:
            self.c = (Q(value),)+(Q(0),)*N

    def __getitem__(self, i):
        return self.c[i]

    def __add__(self, y):
        y = Jet(y)
        return Jet([u+v for u,v in zip(self.c, y.c)])

    __radd__ = __add__

    def __neg__(self):
        return Jet([-v for v in self.c])

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            return Jet([v*y for v in self.c])
        return Jet([sum(self[j]*y[i-j] for j in range(i+1)) for i in range(N+1)])

    __rmul__ = __mul__

    def inv(self):
        a=[1/self[0]]
        for i in range(1,N+1):
            a.append(-sum(self[j]*a[i-j] for j in range(1,i+1))/self[0])
        return Jet(a)

    def __truediv__(self, y):
        return self * Jet(y).inv()

    def __rtruediv__(self, y):
        return self.inv()*y


t = Jet([0,1])

def rational(x):
    p,q = S.fraction(S.cancel(x))
    return Q(int(p),int(q))


def directions(p,h,b):
    v=1/p**2
    a1=1+p
    l1=p*a1
    b1=a1+l1
    ca=1+p*p-2*p*p/h
    cb=1+p*p/h
    ce=(1-p*p)*(1-p*p/h)
    a2=S.cancel(b*(b-ca)/(b*cb-ce))
    l2=b-a2
    beta=S.cancel(l2+a2*p*p-a2*l2)
    assert a2>a1 and l2>0 and beta<0 and b>b1
    G=lambda a,s:s*(s+ca)+a*(cb*s+ce)
    assert G(a1,-b1)==G(a2,-b)==0
    gamma1=ce*a1/b1
    gamma2=ce*a2/b
    m1=(b-gamma2)/(h*(gamma1-gamma2))
    m2=(b-gamma1)/(h*(gamma1-gamma2))
    # Whitened rotation with both physical weights equal to 1/2.
    for a,l,kap in ((a1,l1,(b-b1)/(a1*l1)),(a2,l2,S.Integer(0))):
        q=S.sqrt(kap)
        U=S.Matrix([[1,0],[q*a,0]])
        D=p*p*U.T
        Q0=S.Matrix([[-1-p*p-kap*(l+p*p*a),q*l],[q*l,-a-l]])
        V=S.Matrix([[1+q,q-1],[1-q,1+q]])/S.sqrt(2*(1+q*q))
        U0,D0,Q0=[(V*X*V.T).applyfunc(S.simplify) for X in (U,D,Q0)]
        for x in list(U0)+list(D0)+[Q0[0,1],Q0[1,0]]:
            assert x.is_positive is True
        assert ((U0+D0+Q0)*S.ones(2,1)).applyfunc(S.simplify)==S.zeros(2,1)

    z=S.symbols("z")
    s=1/z+p*p*z-1-p*p
    L=lambda a,x,B:s*(1-h*z)*(a*(1/z-1)-s)/((s+x)*(s+B))
    hidden=S.cancel(m1*L(a1,b1,b)-m2*L(a2,b,b))
    assert S.cancel(hidden+hidden.subs(z,v/z)-v*s)==0
    F=S.cancel(z*s.diff(z)*(z-1-hidden)+(1-z)*(1-p*p))
    basis=[-s,s/(s+b),-beta*s/(s+b)**2]
    Z=[S.Rational(1,k) for k in (2,3,4)]
    A=S.Matrix([[x.subs(z,w) for x in basis] for w in Z])
    B=S.Matrix([F.subs(z,w) for w in Z])
    U0,N0,Lambda=A.inv()*B
    assert S.cancel(F-sum(c*x for c,x in zip([U0,N0,Lambda],basis)))==0
    assert S.cancel(2+U0-N0/b+beta*Lambda/b**2)==0
    assert Lambda!=0
    print("matched whole transform, positive fixed-weight centers",
          f"p={p}, h={h}, b={b}")
    print("  a2 beta m1 m2 U0 N0 Lambda:", a2,beta,m1,m2,U0,N0,Lambda)
    return tuple(map(rational,(p,h,b,a1,l1,a2,l2,beta,m1,m2,U0,N0,Lambda)))


def paths(data):
    p,h,b,a1,l1,a2,l2,beta,m1,m2,U0,N0,Lambda=data
    P=p*p
    v=1/P
    # The chosen polynomial changes agree with the exponentials through degree 3.
    d2=m2*b*t/l2
    kap2=t
    chi2=kap2*a2*l2
    nu2=(1-d2)*kap2*beta
    B2=b+chi2+d2*kap2*beta
    tau1=1+t*t
    P1=P/(1+(v-1)*t*t)
    B1=B2+Lambda*t
    nu1=nu2+N0*t*t
    M1=m1*t*t
    kap1=Jet((b-a1-l1)/(a1*l1))
    d1=Jet(0)
    for _ in range(N+1):
        e1=nu1/((1-d1)*kap1)
        ell1=(a1*P1-e1)/(a1-1)
        b1=a1+ell1
        chi1=B1-b1-d1*nu1/(1-d1)
        kap1=chi1/(a1*ell1)
        d1=M1*a1*(b1+chi1)/(chi1*(1+a1*M1))
    assert not any((d1*kap1*ell1/(b1+(1-d1)*chi1)-M1).c)
    assert not any(((1-d1)*kap1*(ell1+P1*a1-a1*ell1)-nu1).c)
    assert not any((b1+chi1+d1*kap1*(ell1+P1*a1-a1*ell1)-B1).c)
    # Exact mean calibration, then verify the common rescaling through order two.
    u1=(1-P)*(1+nu1/B1)/(tau1*(1-P1))
    u2=1+nu2/B2
    assert (u1/u2).c[:3]==(1,0,U0)
    return ((P1,tau1,u1,kap1,d1,a1,ell1),
            (Jet(P),Jet(1),u2,kap2,d2,a2,Jet(l2)))

def scalar(path,data,z0):
    """Use the actual determinant and the stationary spectral projector."""
    p,h,B0=data[:3]
    P,tau,u,kap,d,a,l=path
    b=a+l
    chi=kap*a*l
    cross=kap*(l+P*a)
    k=1+P
    hh=1-(1-h)*tau
    obs=1/z0+p*p*z0-1-p*p
    s=obs/u

    def det(X):
        return ((X-s-(1-d)*cross)*(d*X-s-(1-d)*b)
                -(1-d)*(1-d)*(b*cross+chi*X))
    X=Jet(obs)
    for _ in range(N):
        X+=det(X)/(obs+B0)
    assert not any(det(X).c)
    dX20=(1-d)*b+d*(1-d)*cross+(1-d)*(1-d)*chi
    dX2=dX20+(1+d)*s-d*X
    def secondary(v,s):
        y=Jet(0)
        for _ in range(N):
            y=d/(v+d*(k-P*y))
        t=-(1-d)*d*(l+P*a*y)/(v-d*(s+(1-d)*cross))
        return y,t
    y,t1=secondary(dX2,s)
    _,t0=secondary(dX20,0)
    z=Jet(z0)
    for _ in range(N):
        z-=(1+P*z*z-(k+X)*z)/(2*p*p*z0-1-p*p-obs)
    assert not any((1+P*z*z-(k+X)*z).c)
    g=(1-d)*(a/z+l)/(s+(1-d)*b-d*X)
    wt=(1-kap*t0*g)*(1-kap*t1)/((1-kap*t0)*(1-kap*t1*g))
    return tau*(wt*z/(1-hh*z)+(1-wt)*y/(1-hh*y))


if __name__=="__main__":
    cases=[(S.Rational(1,3),S.Integer(1),S.Integer(2)),
           (S.Rational(1,3),S.Rational(9999,10000),S.Integer(2)),
           (S.Rational(2,5),S.Rational(1999,2000),S.Integer(2))]
    count=0
    for case in cases:
        data=directions(*case)
        pair=paths(data)
        for z0 in [Q(1,2),Q(2,3),Q(1,3),Q(5,7)]:
            for root in (z0,1/(data[0]*data[0]*z0)):
                diff=scalar(pair[0],data,root)-scalar(pair[1],data,root)
                assert diff.c[:3]==(0,0,0)
                assert diff[3]!=0
                count+=1
                if root==Q(1,2):
                    print("  cubic at physical z0=1/2:",diff[3])
    print("PASS:",len(cases),"rational constructions,",count,"nonzero cubic tests")
    print("The checks do not verify uniform analytic or statistical estimates.")
