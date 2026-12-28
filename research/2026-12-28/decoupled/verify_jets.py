"""Independent rational jet check for Section 12.

This script uses no external package and imports no other file from the note.
It expands the passage roots and stationary scalar directly at positive
frequencies and compares their leading pole coefficients with the two
predicted series. The scenarios are exact spot checks, not the general proof.
"""
from fractions import Fraction as Q

N = 5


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


def primary_and_stationary(z0, p, h, J, E, chi_0, D):
    """Compute each coefficient from the actual two-root formula."""
    return exact_scalar(z0,p,h,t*J,t*E,t*chi_0,t*D,Jet(0))


def exact_scalar(z0,p,h,J,E,chi,d,offset):
    P = p*p
    k = 1+P
    s = 1/z0+P*z0-k
    assert s > 0
    s = s-offset
    # Each input can be a nonlinear jet for the two-scale tests.
    R = p+J
    a = 1+R
    ell = (P*a-E)/R
    # The physical angular mass is kappa.
    kappa = chi/(a*ell)
    b = a+ell
    # Reconstruct the determinant and solve the finite branch afresh.
    cross = kappa*(ell+P*a)
    def polynomial(X):
        return ((X-s-(1-d)*cross)*(d*X-s-(1-d)*b)
                -(1-d)*(1-d)*(b*cross+chi*X))
    X = Jet(s)
    for _ in range(N):
        X += polynomial(X)/(s+(1+p)**2)
    assert all(w==0 for w in polynomial(X).c)
    # Sum of the two X roots from the quadratic determinant.
    dX2 = s+(1-d)*b + d*(s+(1-d)*cross)+(1-d)*(1-d)*chi - d*X
    dX20 = (1-d)*b + d*(1-d)*cross+(1-d)*(1-d)*chi
    def small_root(dX):
        y = Jet(0)
        for _ in range(N):
            y = d/(dX+d*(k-P*y))
        return y
    y = small_root(dX2)
    mu = small_root(dX20)
    def second(w, val, ds):
        return -(1-d)*d*(ell+P*a*w)/(val-d*(ds+(1-d)*cross))
    t0=second(mu,dX20,0)
    ts=second(y,dX2,s)
    z = Jet(z0)
    for _ in range(N):
        z -= (1+P*z*z-(k+X)*z)/(2*P*z0-k-s)
    assert all(v==0 for v in (1+P*z*z-(k+X)*z).c)
    def scalar(z):
        g = (1-d)*(a/z+ell)/(s+(1-d)*b-d*X)
        # This is the projection from the normalized invariant entrance row.
        wt=(1-kappa*t0*g)*(1-kappa*ts)/((1-kappa*t0)*(1-kappa*ts*g))
        H=wt*z/(1-h*z)+(1-wt)*y/(1-h*y)
        return H/(1+h*H)
    z1=scalar(z)
    z2=scalar(1/(P*z))
    XO=lambda v:1/v+P*v-k
    O=(XO(z1)+XO(z2)-2*s)/(2*s)
    G=(P*z1*z2-1)/s
    assert O[0]==G[0]==O[1]==G[1]==0
    return s[0],O,G


def predicted(p,h,J,E,chi,D):
    """The Laurent series at infinity of Section 12, t=1/T."""
    sc = -(1+p)**2
    co = 2*(1+p)*(p+h)
    c1 = (p-h)/(2*(h+p))
    M = D*chi/(1+p)**3
    nu = chi*E/(p*(1+p)**2)
    bp = -E/p
    Bp = bp+chi
    y=Jet(0)
    for _ in range(N):
        y=D*t/(1+(Bp-2*p*D)*t-p*p*D*t*y)
    R=y/(D*(1-h*y))
    Y2=1+sc*nu*t*t/(1+Bp*t)
    DD=(sc*co*M/2)*R*t/(1+bp*t)
    phi=p*y/(1+p*y)
    # Return t*O and G to avoid negative powers.
    O=(Y2*(1+DD)*(1+DD)-1)/sc
    G=co*M/p*R/(1+bp*t)*(-J*t-1/(1+p)+c1*Y2-Y2*DD/2+Y2*(1+DD)*phi)
    return O,G


def interpolate(pairs,x):
    """Newton interpolation using exact divided differences."""
    xs=[a for a,b in pairs]
    ys=[b for a,b in pairs]
    for j in range(1,len(ys)):
        for i in range(len(ys)-1,j-1,-1):
            ys[i]=(ys[i]-ys[i-1])/(xs[i]-xs[i-j])
    value=ys[-1]
    for i in range(len(ys)-2,-1,-1):
        value=ys[i]+(x-xs[i])*value
    return value


def audit(case):
    p,h,J,E,chi,D=case
    sc=-(1+p)**2
    vals=[primary_and_stationary(Q(i,i+2), *case) for i in range(1,17)]
    O,G=predicted(*case)
    for deg in range(2,N+1):
        for idx, target in [(1,O[deg]), (2,G[deg-1])]:
            # Clear (s-sc)^(deg-1), interpolate at independent positive
            # nodes, test at unused nodes, then evaluate at the pole.
            points=[(s,(s-sc)**(deg-1)*obs[idx-1][deg]) for s,*obs in vals]
            m=2*deg+2
            for s,expected in points[m:]:
                if interpolate(points[:m],s)!=expected:
                    raise AssertionError(("polynomial degree",case,deg,idx,s))
            actual=interpolate(points[:m],sc)
            if actual!=target:
                raise AssertionError(("pole coefficient",case,deg,idx,actual,target))
    print("OK", *(str(v) for v in case), "both observables through weight 5")


if __name__=="__main__":
    print("Inputs p h J e chi d, coefficients of the common scale")
    cases=[
        (Q(1,3), Q(1), Q(2,5), Q(-1,7), Q(3,8), Q(-4,9)),
        (Q(2,5), Q(99,100), Q(-2,7), Q(1,5), Q(2,3), Q(1,4)),
        (Q(2,3), Q(49,50), Q(0), Q(0), Q(1,2), Q(2,9)),
        (Q(3,4), Q(1), Q(5,7), Q(2,3), Q(3,2), Q(-1,3)),
    ]
    for scenario in cases:
        audit(scenario)
    print(f"PASS: {len(cases)*8} exact pole coefficients across {len(cases)} paths")

def remove_zeros(series, degree):
    assert all(v == 0 for v in series.c[:degree])
    return Jet(series.c[degree:])


def quotient(a,b,degree):
    # Sufficient precision after multiplication by an observable of
    # order at least three. Only powers up to eight will be inspected.
    return remove_zeros(a,degree)/remove_zeros(b,degree)


def coeff_of_interpolant(points,n):
    xs=[a for a,b in points]
    ys=[b for a,b in points]
    for j in range(1,len(ys)):
        for i in range(len(ys)-1,j-1,-1):
            ys[i]=(ys[i]-ys[i-1])/(xs[i]-xs[i-j])
    accum=[Q(0)]*(n+1)
    for i in reversed(range(len(ys))):
        accum=[u-xs[i]*v for u,v in zip([ys[i]]+accum,accum)]
    return accum[n]


def infer_laurent(vals,degree,power):
    # Clear eight possible poles, reconstruct in powers of the fixed
    # T or the moving W, then check four unused points.
    points=[(node,node**8*val[degree]) for node,val in vals]
    for x,y in points[18:]:
        if interpolate(points[:18],x)!=y:
            raise AssertionError(("two-scale degree",degree,power,x))
    return coeff_of_interpolant(points[:18],8+power)


def check_two_scale(regime):
    p,h=Q(1,3),Q(1)
    b0=(1+p)**2
    c=2*(p+h)
    co=c*(1+p)
    C1=(p-h)/c
    C0=C1-1/(1+p)
    H=t
    ratio={"I-positive":Jet(Q(2,5)),"I-merged":t,"I-close":1-t,
           "II-generic":t,"II-matched":t}[regime]
    d2=t*t*(C1/p if regime=="II-matched" else Q(2,3))
    d1=d2*ratio
    chi1,chi2=H,H*ratio
    M=d2*chi2/(1+p)**3
    regime_i=regime.startswith("I-")
    if regime_i:
        J1,J2=-C0*chi1,-C0*chi2
        e1,e2=-p*c*d1,-p*c*d2
        R1,R2=p+J1,p+J2
        xi1,xi2=J1*J1/R1,J2*J2/R2
        L1,L2=(R1-p*p/R1)/2,(R2-p*p/R2)/2
        beta1,beta2=xi1+chi1,xi2+chi2
        offset=Jet(0)
        if regime=="I-merged":
            A=quotient(xi1-xi2,L1-L2,1)
            intercept=xi1-A*L1
            expected=co*M*h*A*d2*H
        else:
            slope=quotient(xi1*L1-xi2*L2,xi2-xi1,3 if regime=="I-close" else 2)
            intercept=xi1*L1+xi1*slope
            expected=-co*M*(h-p)/2*(chi1-chi2)*(d1*chi1+d2*chi2)
    else:
        J1,J2=Jet(0),-C0*H
        e1,e2=-p*chi2,-p*H+(C0*C0+C0)*H*H-p*c*d2
        def bB(J,e,ch,d):
            R=p+J
            a=1+R
            ell=(a*p*p-e)/R
            return a+ell,a+ell+ch+d*ch*e/(a*ell)
        b1,B1=bB(J1,e1,chi1,d1)
        b2,B2=bB(J2,e2,chi2,d2)
        offset=B2-b0
        assert (B1-B2+c*d2).c[:3] == (0,0,0)
        expected=co*M*H*H*h*d2
        exp_product=co*M/p*H*H*(C1*chi2-p*d2)
    vals=[]
    products=[]
    for j in range(1,23):
        z0=Q(j,j+2)
        s,O1,P1=exact_scalar(z0,p,h,J1,e1,chi1,d1,offset)
        _,O2,P2=exact_scalar(z0,p,h,J2,e2,chi2,d2,offset)
        T=s+b0
        if regime_i:
            alpha=A if regime=="I-merged" else T
            psi=T+intercept if regime=="I-merged" else slope*T+intercept
            obs=(T+beta1)*(T+beta2)*(alpha*(O1-O2)+psi*(P1-P2))
        else:
            # T is W on the shifted positive interval.
            mult=(T+b1-B2)*(T+b2-B2)*T*T
            obs=mult*(O1-O2)
            products.append((T,mult*(P1-P2)))
        vals.append((T,obs))
    n=7 if regime=="I-positive" else 8
    for j in (n-1,n):
        actual=infer_laurent(vals,j,-1 if regime_i else 0)
        if actual!=expected[j]:
            raise AssertionError((regime,j,actual,expected[j]))
        if products:
            prod=infer_laurent(products,j,0)
            if prod!=exp_product[j]:
                raise AssertionError((regime,"product",j,prod,exp_product[j]))
    print("OK",regime,"order",n,"tested coefficient",expected[n],
          *(("product",exp_product[n]) if products else ()))


if __name__=="__main__":
    N=8
    t=Jet([0,1])
    for name in ("I-positive","I-close","I-merged","II-generic","II-matched"):
        check_two_scale(name)
    print("PASS: two-scale Laurent tests through order eight")
