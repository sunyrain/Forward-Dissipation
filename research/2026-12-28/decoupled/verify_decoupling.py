"""Exact identities for Uniform recovery at a decoupled two-state limit.

Run with `python -I -B verify_decoupling.py` and SymPy. No project import,
external data, sampling, root fitting, or floating point arithmetic is needed.
This checks algebra. Analytic estimates and earlier inputs are separate.
"""
import sys
import sympy as S

checks = 0


def exact(name, value, target=0):
    global checks
    val = S.factor(S.together(value - target))
    if val != 0:
        raise AssertionError(f"{name}: {val}")
    checks += 1
    print(f"ok {checks:03d} {name}", flush=True)


p, h, z, s, b, a, c, l, d, X, y = S.symbols("p h z s b a c l d X y")
P = p**2
k = 1 + P
v = 1 / P
sc = -(1 + p)**2
cc = 2 * (p + h)
co = (1 + p) * cc
tc = h + 2 * p
C1 = (p - h) / cc
C0 = C1 - 1 / (1 + p)
ca = k - 2 * P / h
cb = 1 + P / h
ce = (1 - P) * (1 - P / h)
XF = lambda z: 1 / z + P * z - k
GG = lambda a, s: s * (s + ca) + a * (cb * s + ce)
star = lambda f: f.subs(z, 1 / (P * z))
sumz = lambda f: f + star(f)


def frame():
    q = (c + l) / b
    chi = c * l
    E = (l + P*c)*q - chi
    B = b + chi + d*E
    N = b + (1-d)*chi
    nu = (1-d)*E
    D = d/(1-d)
    U = S.Matrix([[1, 0], [(1-d)*c, d]])
    Q = S.Matrix([[-k-(1-d)*(l+P*c)*q, (1-d)*l],
                  [(1-d)*l, -(1-d)*b-k*d]])
    for j, g in enumerate((U + Q + P*U.T)*S.Matrix([1, q])):
        exact(f"row sum {j}", g)
    exact("cone", b*E, P*c*c+(k-b)*c*l+l*l)
    exact("pencil cross product", (l+P*c*z)*(c/z+l), b*(l+P*c)*q+chi*XF(z))
    R = XF(z) - s
    de = (U/z+Q+z*P*U.T-s*S.eye(2)).det()
    exact("primary fold", de, -(1-d)*(R*(s+B-D*R)-nu*s))
    L = S.symbols("S")
    def folded(t):
        return t*(s+B-D*t)-nu*s
    exact("secondary shift", folded((s+B)/D-L), folded(L))
    exact("secondary direction", d*((s+B)/D-L-(1-d)*(l+P*c)*q),
          (1-d)*(s+N-D*L))
    gg, tt, tt0, zeta, mu = S.symbols("g t t_0 zz mu")
    wt = ((1-tt0*gg)*(1-tt*q))/((1-tt0*q)*(1-tt*gg))
    exact("stationary projector", wt-1, (gg-q)*(tt-tt0)/((1-tt0*q)*(1-tt*gg)))
    H = (1+zeta)*z/(1-h*z)-zeta*y/(1-h*y)
    exact("fractional transform", H/(1+h*H)-z,
          zeta*(z-y)*(1-h*z)/(1-h*y+h*zeta*(z-y)))
    t = -d*(l+P*c*y)/(s+N-D*L)
    t0 = -d*(l+P*c*mu)/N
    exact("second scalar direction", N*(t-t0)/(d*l),
          (s-D*L+P*c/l*(mu*(s+N-D*L)-N*y))/(s+N-D*L))
    exact("first scalar direction", (c/z+l)/(q*(s+b-D*L))-1,
          ((c/q)*(1/z-1)-s+D*L)/(s+b-D*L))
    exact("second fold weight", D*nu**2, d*q*l/N * N/l * E/q * nu)


def profiles():
    F = (1-h*z)*(a*(1/z-1)-s)
    Q = z*S.diff(XF(z), z)*F
    f = h*(a+s)-a*P
    t = X+k
    SP = 2*(a*t-a-s-a*h)+t*f/P
    SO = (t*t-4*P)*f/(2*P)
    exact("product numerator", sumz(F), SP.subs(X, XF(z)))
    exact("fold numerator", sumz(Q)/2, SO.subs(X, XF(z)))
    exact("homogeneous profile", SP.subs(X,s), h*v*GG(a,s))
    exact("product derivative", sumz(z-1)-(v-1), v*XF(z))
    U = z*S.diff(XF(z),z)*(z-1)+(1-z)*(1-P)
    exact("folded observable derivative", sumz(U)/(2*XF(z)), (XF(z)+1+3*P)/(2*P))
    exact("visible determinant", ca*cb-ce, 2*P*(1-P/h**2))
    exact("axis triple", GG(b,-b), b*P*(k-b-2*h)/h)
    m, t0 = S.symbols("m t_0")
    f0 = (m-h)*(h-t0-m)
    exact("axis quartic", S.rem(S.Poly(f0+f0.subs(m,t0-m),m),
          S.Poly(m*m-t0*m+P,m)).as_expr(), -2*((t0-h)**2-P))
    R = S.symbols("R")
    br = k+R+P/R
    exact("angular zero", GG(1+R,-br), -(1+R)*(R+h)*P*(R**2-P)/(h*R**2))
    exact("pole factor", XF(z)+br, (1+R*z)*(R+P*z)/(R*z))
    exact("angular numerator", (1+R)*(1/z-1)-XF(z), (1-z)*(R+P*z)/z)
    exact("second angular zero", (R+P*z).subs(z,-R/P))
    exact("interpolation ratio", (z*S.diff(XF(z),z)/2).subs(z,-1/R), (R-P/R)/2)
    return F,Q,SP,SO

def mixed(SP, SO):
    a0 = b*(b-ca)/(cb*b-ce)
    den = h*(cb*b-ce)
    W = -b*h-h*h+h*k-P
    H = (b-k)**2-4*P
    ep = b-a+a*P-a*(b-a)
    f = lambda value: S.factor(S.together(value.subs({X:-b,s:-b}).subs(a,a0)))
    exact("mixed product cancellation", f(SP))
    exact("mixed angular error", f(ep), b*P*H*W/den**2)
    exact("mixed folded numerator", f(SO), b*H*W/den)
    exact("mixed signed ratio", f(b*ep*SP.diff(X)/SO), 2*b*b*P*(P-h*h)/den**2)
    Eq = -s*SP.diff(X)*(b-a)/b*SO - a*(b-a)*SO
    Eq -= ep*s*SO.diff(X)-ep*s*SP.diff(X)*(P*a/(b-a)+h-(X+k)/2)
    Eq -= ep**2*s*b/(b-a)
    # Explicit nonzero denominator for the factored obstruction.
    num = -4*b**3*h*p**8*(P-h*h)*(k-b-2*h)*H*W
    mult = 2*p**6*(k-b-2*h)*(-den)**3
    exact("mixed obstruction", f(Eq)*mult, num)


def offcritical():
    R, L, D = S.symbols("R L D")
    t = P/R
    U, V = h+R+t, (h*h-R*R-t*t)/2
    g, alpha, K = R-t, R-t-L, h+2*t+2*L
    exact("common first coefficient", g-2*alpha+U, K)
    exact("noncritical cubic", (-g*g+2*alpha**2-K*K)/2+(R+t-alpha)*U+V,
          P-L*(U+L))
    w = S.symbols("w")
    log_derivative = (R/(1+R*w)-1/(z-w)+h/(1-h*w))
    exact("secondary log coefficient", log_derivative.subs({w:0,z:-R/P}), U)
    exact("secondary second log coefficient",
          log_derivative.diff(w).subs({w:0,z:-R/P})/2, V)
    exact("mu and y contribution", ((s+b)/b-b/(s+b))/s, 1/b+1/(s+b))
    exact("secondary quadratic", (1+D*(k-k-R-t))*(D+(R+t)*D**2), D-(R+t)**2*D**3)


def top_expansion():
    J, w, T, Y, D, q = S.symbols("J w T Y D q")
    z0 = -1/p
    zz = z0+q*w*Y-p*q*q*w*w*Y**2/2
    def coeff(f, deg):
        return S.diff(f, q, deg).subs(q, 0)/S.factorial(deg)
    exact("folded edge quadratic", coeff(XF(zz),2), -p**3*w*w*Y*Y)
    exact("folded edge cubic", coeff(XF(zz),3))
    num = (1+p+q*q*J)*(1/zz-1)-sc-q*q*T
    exact("zero of the angular numerator", coeff(num,0))
    exact("first edge numerator", coeff(num,1), -(1+p)*P*w*Y)
    exact("second edge numerator", coeff(num,2), -(1+p)*J-(1+p)*p**3*w*w*Y**2/2-T)
    CZ = (1-h*z)*(z-y)/(1-h*y)
    exact("projector derivative", (CZ.diff(z)/CZ).subs(z,z0), -p/(1+p*y)-p*h/(h+p))
    exact("projector second multiplier", (1-h*(z-y)/(1-h*y))/CZ,1/(z-y))
    # L1 carries the factors (-sc)(1+p*y), (-1-p)*P*w*Y and M/T1/T2.
    exact("first coefficient factor", CZ.subs(z,z0)*sc*(1+p*y)*(-(1+p))*P,
          sc*co/2*(1+p*y)**2/(1-h*y))
    ratio = S.cancel(coeff(num,2)/coeff(num,1)*Y/(p*w))
    exact("second coefficient factor", ratio.subs(w**2,-T/p**3),
          -J/T+Y*Y/2-1/(1+p))
    E = -Y*Y/2+D*(-J/T+Y*Y/2-1/(1+p)-h*Y*Y/(h+p))-Y*Y*D*(1+D)/(1+p*y)
    exact("top product bracket", E+Y*Y*(1+D)**2/2,
          D*(-J/T-1/(1+p)+C1*Y*Y-Y*Y*D/2+Y*Y*(1+D)*p*y/(1+p*y)))

def critical():
    # First compute the series by substitution in the inverse, without reducing L.
    x, y, L, K, J0 = S.symbols("x y L K J_0")
    B, g, b0, C, J = S.symbols("B g b0 C J")
    a0 = 2*g*C
    f1 = p*x
    f2 = p*x*(p*x-B)
    f3 = p*x*((p*x-B)**2+P*x*x)
    r1 = tc*x-B
    r2 = r1*r1+P*x*x
    r3 = r1**3+P*x*x*(2*r1+2*p*x-B)
    D1 = r1-b0
    D2 = r2-b0*D1
    D3 = r3-b0*D2
    V1 = -J+f1
    V2 = C1*a0-C/2+f2
    V3 = -C1*a0*B-C*D1/2+f3+f1*(a0+C)
    O1 = -g*B+D1
    O2 = g*B**2-g*a0/4+D2+a0/2
    O3 = -g*B**3+g*a0*B/2+D3+a0*(D1-B)/2
    P1 = C0*D1+V1
    P2 = C0*D2+V1*D1+V2
    P3 = C0*D3+V1*D2+V2*D1+V3
    # Generic scalar coefficient arrays in inverse powers of T.
    class Series:
        def __init__(self, values):
            self.c = (list(values)+[S.Integer(0)]*6)[:6]
        def __add__(self, other):
            if not isinstance(other,Series):
                other=Series([other])
            return Series([u+v for u,v in zip(self.c, other.c)])
        __radd__ = __add__
        def __neg__(self):
            return Series([-u for u in self.c])
        def __sub__(self, other):
            return self+(-other)
        def __rsub__(self, other):
            return (-self)+other
        def __mul__(self, other):
            if not isinstance(other,Series):
                other=Series([other])
            return Series([sum(self.c[j]*other.c[k-j] for j in range(k+1)) for k in range(6)])
        __rmul__ = __mul__
        def inv(self):
            assert self.c[0] == 1
            u = [S.Integer(1)]
            for n in range(1,6):
                u.append(-sum(self.c[j]*u[n-j] for j in range(1,n+1)))
            return Series(u)
    t = Series([0,1])
    yr = t*x
    for _ in range(4):
        yr = t*x*(1+t*(B-2*p*x)-t*x*P*yr).inv()
    R = yr*(1-h*yr).inv()*(1/x)
    phi = p*yr*(1+p*yr).inv()
    for j, val in enumerate([1,r1,r2,r3]):
        exact(f"secondary coefficient {j}",R.c[j+1],val)
    for j, val in enumerate([f1,f2,f3]):
        exact(f"secondary product {j+1}",phi.c[j+1],val)
    D = C*t*R*(1+b0*t).inv()
    a1 = a0*t*t*(1+B*t).inv()
    Y2 = 1+a1
    Y = 1+a1*S.Rational(1,2)-a1*a1*S.Rational(1,8)
    os = Y*(1+D)-1
    ps = R*(1+b0*t).inv()*(-J*t-1/(1+p)+C1*Y2-Y2*D*S.Rational(1,2)+Y2*(1+D)*phi)
    for j,val in enumerate([O1,O2,O3]):
        exact(f"fold series {j+1}",os.c[j+3]/C,val)
    for j,val in enumerate([P1,P2,P3]):
        exact(f"product series {j+1}",ps.c[j+2],val)

    sub = {g:L/cc,b0:-L*x,B:-L*x-K*y,C:(h+p)*K*x*y,
           J:J0+(C0*(tc+2*L-K)+p)*x}
    def sec(f):
        u=f.subs(sub)
        return S.cancel((u-u.xreplace({x:y,y:x}))/(x-y))
    eq1=(1+L/cc)*K-(L/cc+2)*L-tc
    eq2=(1+L/cc)*(L**2-K**2)+2*L**2+3*tc*L+tc**2+P
    exact("first fold comparison",sec(O1),-eq1)
    exact("second fold comparison",sec(O2),(x+y)*eq2)
    exact("first product comparison",sec(P1))
    for i,l0 in enumerate([0,-tc]):
        exact(f"zero displacement test {i}",eq2.subs({L:l0,K:tc+2*l0}),P)
    qrel=L**2+(tc-P/h)*L-cc*P/h
    krel=2*L+tc-P/h
    ksol=(L*L+2*cc*L+cc*tc)/(L+cc)
    exact("K from first equation",eq1.subs(K,ksol))
    exact("L quadratic",eq2.subs(K,ksol),-h*qrel/(L+cc))
    exact("K reduction",ksol-krel,-qrel/(L+cc))
    def red(f):
        num,den=S.fraction(S.cancel(f.subs(K,krel)))
        assert not den.has(L)
        return S.factor(S.rem(num,qrel,L)/den)
    O3r=red(sec(O3))
    exact("reduced third fold comparison",O3r,
          P/h*(p*(2*h+p)*(x*x+x*y+y*y)+(h+p)*krel*x*y))
    E2=red(sec(P2))
    exact("common offset coefficient",E2.diff(J0),-P/h)
    j0=S.factor(E2.subs(J0,0)*h/P)
    exact("common offset symmetry",j0,j0.xreplace({x:y,y:x}))
    E3=red(sec(P3).subs(J0,j0))
    def symmetric_pair(f):
        poly=S.Poly(f,x,y)
        ax=poly.coeff_monomial(x*x)
        bx=poly.coeff_monomial(x*y)
        exact("symmetric quadratic",f,ax*(x*x+y*y)+bx*x*y)
        return ax,bx
    op,oq=symmetric_pair(O3r)
    pp,pq=symmetric_pair(E3)
    det=red(pp*oq-pq*op)
    t=p/h
    A=-2*(p+1)-2*(3*p+1)*t-6*p*t**2+(10*p+12)*t**3+7*(p+1)*t**4+(p+1)*t**5
    B0=t**2*(2*p-2+(27*p+5)*t+(49*p+19)*t*t+(23*p+9)*t**3+(3*p+1)*t**4)
    exact("mixed determinant",det,p**4*h**3/(2*(h+p)*(p+1))*(L/h*A+B0))
    exact("K square",red(K*K/h**2),(1+2*t-t**2)**2+8*(1+t)*t**2)
    u=S.symbols("u")
    lt=(S.Rational(1,2)+u)/(1+u)
    sign=9*lt**2*(2+lt)**2-(1+lt)**2*((1+2*lt-lt**2)**2+8*(1+lt)*lt**2)
    exact("positive polynomial coefficients",sign*(1+u)**6,
          sum(q*u**j for j,q in enumerate([27,480,2084,3840,3296,1152,64]))/64)
    bound=-2-2*u+12*u**3+7*u**4+u**5
    exact("convex endpoint",bound.subs(u,S.Rational(1,2)),-S.Rational(33,32))

def unbounded(SP, SO):
    H, T, u, x, y1, y2 = S.symbols("H T u x y1 y2")
    # Regime I, derivative after extracting M.
    g = T+H
    a0 = cc*d*H
    C = -a0/2
    R = 1/g - h*d/g**2
    Y2 = 1+a0/(T*(g+cc*d))
    Dn = R/(T+cc*d)
    D = C*Dn
    O = -1/(g+cc*d) + T*Y2*Dn*(1+D/2)
    G = T*Dn*(C0*H/T-1/(1+p)+C1*Y2-Y2*D/2+Y2*(1+D)*p*d/g)/p
    Or = S.factor(O.diff(d).subs(d,0))
    Gr = S.factor(G.diff(d).subs(d,0))
    exact("regime I folded poles",Or,(-h*T-cc*H/4)/(T*g*g))
    exact("regime I product poles",Gr,(-cc*C0/T**2-h*C0/(T*g)+(p*(T+2*H)-cc*H/4)/(T*g*g))/p)
    exact("regime I double residue",S.cancel(Or*g*g).subs(T,-H),-(h-p)/2)
    W=T*(T+H)*(T+x*H)
    residue = lambda f:S.residue(f.subs(T,1/u)/u**2,u,0)
    value = residue(S.cancel(W*(y1*Or-y2*Or.subs(H,x*H))))
    exact("two-scale residue",value,-(h-p)/2*H*(1-x)*(y1*H+y2*H*x))
    W0=T*(T+H)
    exact("merged folded residue",residue(Or.subs(H,0)*W0),-h*H)
    exact("merged product residue",residue(Gr.subs(H,0)*T*W0))

    # Regime II. The leading simultaneous profile and later polynomial tests.
    j1,j2=S.symbols("j1 j2")
    n1=((C0*T-j1)*(T+1+x)+C1*x)*(T+1)
    n2=((C0*T-j2)*(T+1+x)+C1*x)*(T+x)
    exact("scaled obstruction",S.cancel((n1-n2)/(x-1)).subs(T,-1-x),-C1*x)
    exact("regime II angular offsets",(n1-n2).subs({x:0,j1:0,j2:-C0}))
    at={s:sc,X:sc,a:1+p}
    exact("product folded derivative",SP.diff(X).subs(at),co*C1/p)
    exact("folded derivative",SO.diff(X).subs(at),co)
    exact("product angular derivative",SP.diff(a).subs(at),-co/p)
    exact("product signed frequency derivative",(SP.diff(X)+SP.diff(s)).subs(at),co*C0/p)
    exact("folded angular derivative",SO.diff(a).subs(at))
    exact("folded frequency derivative",(SO.diff(X)+SO.diff(s)).subs(at),co)
    exact("secondary multiplier",(P*a/(sc*(-1)-a)+h-(X+k)/2).subs(at),tc)
    k2 = S.symbols("k2")
    W = S.symbols("W")
    def constant(f):
        return S.expand(S.cancel(f)).coeff(W,0)
    op=(W-H)*(W-k2)*W**2
    nu_over_M=-H/(cc*d)
    dB=-cc*d
    exact("first shifted folded denominator",constant(-nu_over_M*dB*op/W**2), -H**2*k2)
    exact("second shifted folded denominator",constant(nu_over_M*dB**2*op/W**3),cc*d*H*(H+k2))
    exact("final folded obstruction",cc*d*H**2-tc*d*H**2,h*d*H**2)


def contacts():
    """Check the final analytic matching construction on rational models."""
    for v0,h0,B1 in [(9,S.Integer(1),S.Integer(2)),
                     (4,S.Rational(99,100),S.Rational(5,2)),
                     (S.Rational(25,4),S.Rational(199,200),S.Integer(2))]:
        pp=1/S.sqrt(v0)
        sub={p:pp,h:h0}
        a1=S.cancel((B1*(B1-ca)/(cb*B1-ce)).subs(sub))
        a2=1+pp
        r1=a1-1
        b1=1+pp**2+r1+pp**2/r1
        b2=(1+pp)**2
        B2=b1
        gamma1=S.cancel(ce.subs(sub)*a1/B1)
        gamma2=S.cancel(ce.subs(sub)*a2/b2)
        m1=(b1-gamma2)/(h0*(gamma1-gamma2))
        m2=(b1-gamma1)/(h0*(gamma1-gamma2))
        label=f"v={v0}, h={h0}"
        exact(f"first cancelled factor {label}",GG(a1,-B1).subs(sub))
        exact(f"second cancelled factor {label}",GG(a2,-b2).subs(sub))
        assert B1>b1 and B2>b2
        for aa,bb,BB in ((a1,b1,B1),(a2,b2,B2)):
            ll=bb-aa
            q=S.sqrt((BB-bb)/(aa*ll))
            U=S.Matrix([[1,0],[q*aa,0]])
            D=pp**2*U.T
            Q=S.Matrix([[-1-pp**2-q**2*(ll+pp**2*aa),q*ll],[q*ll,-bb]])
            A=S.Matrix([[1+q,q-1],[1-q,1+q]])/S.sqrt(2*(1+q**2))
            U1,D1,Q1=[(A*matrix*A.T).applyfunc(S.radsimp) for matrix in (U,D,Q)]
            for ent in list(U1)+list(D1)+[Q1[0,1],Q1[1,0]]:
                if S.simplify(ent).is_positive is not True:
                    raise AssertionError(("physical positivity",label,ent))
            for j,row in enumerate((U1+D1+Q1)*S.ones(2,1)):
                exact(f"fixed metric row sum {j}, B={BB} {label}",S.simplify(row))
        xs=XF(z).subs(p,pp)
        zp=S.diff(xs,z)
        def H(aa,bb,BB):
            return xs*(1-h0*z)*(aa*(1/z-1)-xs)/((xs+bb)*(xs+BB))
        G=S.cancel(m1*H(a1,b1,B1)-m2*H(a2,b2,B2))
        exact(f"matched reflected sum {label}",G+G.subs(z,v0/z),v0*xs)
        goal=S.cancel(z*zp*(z-1-G)+(1-z)*(1-pp**2))
        vs=[-xs,xs/(xs+B1),-xs/(xs+B2)]
        nodes=[S.Rational(1,i) for i in (2,3,4)]
        A=S.Matrix([[f.subs(z,w) for f in vs] for w in nodes])
        vals=S.Matrix([goal.subs(z,w) for w in nodes])
        U,V1,V2=A.inv()*vals
        actual=S.cancel(vs[0]*U+vs[1]*V1+vs[2]*V2)
        exact(f"fold tangency {label}",goal,actual)
        dZ=(actual-(1-z)*(1-pp**2))/zp+z*G
        exact(f"individual transform derivative {label}",(dZ+z*(1-z))/(1-h0*z)**2)
        exact(f"fixed mean compatibility {label}",2+U-V1/B1+V2/B2)


if __name__ == "__main__":
    print("Uniform recovery at a decoupled two-state limit")
    print("Python",sys.version.split()[0],"SymPy",S.__version__)
    frame()
    F,Q,SP,SO=profiles()
    mixed(SP,SO)
    offcritical()
    top_expansion()
    critical()
    unbounded(SP, SO)
    contacts()
    print(f"PASS: {checks} exact identities")
    print("Algebra only. See the note for analytic estimates and prior inputs.")
