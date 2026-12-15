"""Exact checks for Sections 3, 8--10 and the four-state construction.
Run python calculations/budget.py with assertions enabled. No downloaded data.
"""
from fractions import Fraction as F
from math import prod, log

def moments7(R, rho):
    """Taylor coefficients of the small root, through degree seven."""
    assert R[0] == 1 + rho
    f = [F(1)]
    for j in range(1, 8):
        f.append((rho*sum(f[i]*f[j-i] for i in range(1, j))
                  - sum(f[i]*R[j-i] for i in range(j)))/(1-rho))
    return f

def six_matching():
    # Base ring. x,y are the exit rates from sites 2 and 3 along the ring.
    u = [F(9, 10), F(1), F(11, 10)]
    w, v, b = F(1, 100), F(11, 10), F(1, 500)
    U = prod(u)
    rho = w**3/U
    a,x,y = [ui+w for ui in u]
    t1,t2,t3 = [ui*w for ui in u]
    G,H = x+y, x*y-t2
    assert G == F(53,25) and H == F(11111,10000)
    W = H-G/v+1/v**2
    c = b*v*W/U
    poly = [1+rho, (a*G+H-t1-t3+b*(G-1/v))/U, (a+G+b)/U, 1/U]
    R = [poly[0]]+[(poly[j] if j<4 else 0)+c*(-v)**(j-1) for j in range(1,8)]
    # Independent expansion after multiplying by (1+vs).
    p = [U*(1+rho), a*G+H-t1-t3, a+G, F(1)]
    for j in range(1,8):
        val = (p[j] if j<4 else 0) + v*(p[j-1] if j<=4 else 0)
        val += b*v*([H,G,1][j-1] if j<=3 else 0)
        assert U*(R[j]+v*R[j-1]) == val
    f = moments7(R,rho)
    # Only the two roots of the first determinant are candidates.
    disc = f[4]*f[6]-f[5]**2
    assert disc != 0
    t = -(R[4]*f[6]+R[6]*f[4]-2*R[5]*f[5])/disc
    rr = rho+t
    assert rho == F(1,990000)
    assert F(61993,10**12) < rr < F(61994,10**12)
    r = [r0+t*fi for r0,fi in zip(R,f)]
    V = -r[5]/r[4]
    assert r[4]*r[6] == r[5]**2 and V>0 and V!=v
    assert r[7]+V*r[6] != 0 and R[7]+v*R[6]==0
    C = -r[4]/V**3
    altU = 1/(r[3]-C*V**2)
    B = C*altU/(V*(H-G/V+1/V**2))
    A = altU*(r[2]+C*V)-G-B
    S = A*G+H+B*(G-1/V)-(r[1]-C)*altU
    T = A*H-(1+rr)*altU
    assert min(altU,A,S,B,V)>0
    lo,hi = F(19,20), F(1)
    assert hi < G/2 and lo*(G-lo)>H and hi < T/S < G-hi
    def residual(z):
        L = (T-S*z)/(G-2*z)
        M = z*(G-z)-H
        assert 0<L<S and M>0
        return L*(S-L)*M-rr*altU**2
    assert residual(lo)<0<residual(hi)
    # Coefficients of the alternative depend only on S and T, so these
    # identities hold at any root in the certified interval for z.
    pn = [A*H-T, A*G+H-S, A+G, F(1)]
    R2 = [pn[0]/altU]
    for j in range(1,8):
        val = (pn[j] if j<4 else 0) + V*(pn[j-1] if j<=4 else 0)
        val += B*V*([H,G,1][j-1] if j<=3 else 0)
        R2.append(val/altU - V*R2[-1])
    g = moments7(R2,rr)
    assert g[:7]==f[:7] and g[7]!=f[7]
    print("Two four-state networks, six equal moments, seventh different.")
    print("Affinities (rounded): {:.8f}, {:.8f}".format(-log(rho),-log(rr)))
    print("Other exp(-A) strictly between 6.1993e-8 and 6.1994e-8.")
    print("Positive edge products certified by a root in (0.95,1).")

def mixed_signs():
    """Check the normalized divided differences at repeated and distinct nodes."""
    from itertools import product
    def h(nodes, top):
        a = [F(1)]+[F(0)]*top
        for x in nodes:
            for j in range(1,top+1):
                a[j] += x*a[j-1]
        return a
    cases = 0
    for m,d in product(range(3,8),range(1,4)):
        k=m+2*d
        for seed,x,z in product((F(1),F(1,100)),(F(0),F(1,3),F(1)),(F(0),F(3,5),F(1))):
            X=[1,seed]+[x]*(k-1)
            H=h(X,m-1)
            Z=h(X+[z],m-1)
            b=H[-2]/H[-1]
            assert 0<b<1
            Q=Z[-3]-2*b*Z[-2]+b*b*Z[-1]
            assert Q==(1-b*z)*(Z[-3]-b*Z[-2])<0 and Z[-3]>0
            cases+=1
    print("Limiting sign tests, including coalescence and infinity:",cases)

def bare_four():
    """Bare formula versus two identical reversible leaves at each site."""
    import sympy as sp
    s = sp.symbols("s")
    F = sp.Rational
    u, w = F(10611,1184), F(131,1184)
    D = u + w + s
    for e in (-1, 1):
        h = (768 + e*64*sp.sqrt(13))/131
        d = F(1845,4847) + e*F(5634,63011)*sp.sqrt(13)
        assert h > 4 and d > 0
        D += d*s/(s+h)
    R = (592*s**3+12763*s**2+83456*s+167936)/(41*(131*s**2+1536*s+4096))
    assert sp.cancel(sp.together(D/(u+w)-R), extension=sp.sqrt(13)) == 0
    D = sp.cancel((u+w)*R)

    def coefficients(u, w, D):
        assert D.subs(s,0) == u+w
        assert sp.simplify(D.subs(s,-4) - 2*sp.sqrt(u*w)) == 0
        a = [sp.S.One]
        g = sp.series(D,s,0,5).removeO().expand()
        for k in range(1,5):
            cross = w*sum(a[i]*a[k-i] for i in range(1,k))
            rest = sum(g.coeff(s,i)*a[k-i] for i in range(1,k+1))
            a.append(sp.simplify((cross-rest)/(u-w)))
        return sp.series(sum(x*s**i for i,x in enumerate(a))**3,s,0,5).removeO().expand()

    p = coefficients(sp.Integer(9),sp.Integer(1),10+s)
    q = coefficients(u,w,D)
    assert p == q
    raw = [(-1)**k*sp.factorial(k)*p.coeff(s,k) for k in range(1,5)]
    assert raw == [F(3,8),F(51,256),F(1149,8192),F(32805,262144)]
    b4 = sp.series(1/p,s,0,5).removeO().expand().coeff(s,4)
    assert -b4/p.coeff(s,4) == F(1,729)
    assert (w/u)**3 == F(1,729)**2
    print(raw, -b4/p.coeff(s,4), (w/u)**3)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    six_matching()
    mixed_signs()
    bare_four()
