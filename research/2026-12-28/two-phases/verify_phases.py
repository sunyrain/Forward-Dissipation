"""Exact algebra for Two gaps at a coupled two-phase limit.

Run with python -I -B verify_phases.py and SymPy.  No files are read or written.
These checks do not address the analytic or statistical arguments.
"""
import sys
import sympy as S

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

print("Python", sys.version.split()[0], "SymPy", S.__version__)
zero_count = 0


def zero(expr, name, relation=None, var=None):
    global zero_count
    n = S.cancel(expr).as_numer_denom()[0]
    if relation is not None:
        n = S.rem(n, relation, var)
    assert S.expand(n) == 0, (name, S.factor(n))
    zero_count += 1


def matrix_zero(M, name):
    for e in M:
        zero(e, name)


a, b, d, be, c, f, t, g, h, r = S.symbols("a b d beta c f t g h rho")
w, u, v, C, z, X, y, q = S.symbols("w u v C z chi theta0 theta1")
# v denotes the affine function v_1, r denotes rho.
K = w + X
A, B = a*b*K, d*be*K
F, G = u*w-y, v*w-q
P = u*v*w-u*q-v*y-(a*d+b*be)*w-2*b*be*X
p, k = (a*w+be*K*C)/F, (b*K+d*w*C)/G
Z, gam = r*d/a, r*be/a
J0, W = a*d*w**2-b*be*K**2, P-2*B*C
T = B*C**2-P*C+A
bal = {q: b*be*X**2/y}


def balance(e):
    return S.cancel(e.subs(bal).subs(b, r**2*d*be/a))


zero((F*G-w*P-a*d*w**2-b*be*K**2).subs(bal), "FG")
zero(((p*k-C)*F*G-w*T).subs(bal), "quadratic recurrence")
MA = S.Matrix([[0, a*w], [b*K, 0]])
MB = S.Matrix([[0, be*K], [d*w, 0]])
MC = -S.diag(F, G)
zero(((MC+MA/z+z*MB).det()-w*(P-A/z**2-B*z**2)).subs(bal), "pencil")
matrix_zero((S.diag(1, 1/Z)*MA-r*MB.T*S.diag(1, 1/Z)).applyfunc(balance),
            "active metric")

sub0 = {g: be*f*c/(b*t)}
sub1 = {X: f*c/b, q: f*t, y: g*c}
U = S.Matrix([[0, a, 0], [b, 0, 0], [c, 0, 0]])
D = S.Matrix([[0, be, g], [d, 0, 0], [0, 0, 0]])
Q = S.Matrix([[-u, 0, 0], [0, -v, f], [0, t, -w]])
zero(((-Q-U/z-z*D).det()-(P-A/z**2-B*z**2).subs(sub1)).subs(sub0),
     "full determinant")
l = ((c*v+t*b+d*t*C)/G).subs(sub1)
zero((w*l-c-t*k.subs(sub1)), "last row")
# Reduce lp by first using pk=C.
zero(((c*p+t*C)/w-(a*c+(u*t+be*c)*C)/F).subs(sub1).subs(sub0), "lp")
zero(S.together((v*k-b-d*C).subs(sub1)-f*l), "k equation")
zero(((u*p-be*C-a)-g*(a*c+(u*t+be*c)*C)/F).subs(sub1).subs(sub0),
     "p equation")

H = S.Matrix([[C, p], [k, C]])/(1-C)
e = S.ones(2, 1)
m, R = (p+k+2*C)/(2*(1-C)), (k-p)/(2*(1-C))
matrix_zero(H*e-S.Matrix([m-R, m+R]), "active column")
matrix_zero(e.T*H-S.Matrix([[m+R, m-R]]), "active row")
L = S.Symbol("L")
cyc = S.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
cc = (h+L)/(h+1)
Ur, Dr = S.diag(cc, L, L)*cyc, S.diag(1, 1, cc)*cyc.T
Qr = -S.diag(*list((Ur/h+h*Dr)*S.ones(3, 1)))
Vr = (Qr+Ur)*Ur
zero(sum(Ur*Vr-Vr*Ur)/3+h**2*L*(L-1)**2/(3*(h+1)**2), "asymmetry")
print("Sections 3-4: both pencils, crossing equations, pair and three-cycle test")

w0 = S.Symbol("w0")
rels = {a: b-h*(be-d), t: -c/h, f: X*b/c, g: -h*X*be/c,
        y: -h*X*be, q: -X*b/h, u: w+(b-h*(be-d))/h+h*be-w0,
        v: w+b/h+h*d-w0, L: c/(h*(be-d))}
P0 = (c*v+t*b-L*b*K)*F+(a*c+L*a*w)*G
P1 = (d*t-L*d*w)*F+(u*t+be*c+L*be*K)*G
r0 = S.Poly(S.cancel(P0.subs(rels, simultaneous=True)), w)
r1 = S.Poly(S.cancel(P1.subs(rels, simultaneous=True)), w)
assert r0.degree() == r1.degree() == 2
sol = b/h-be+h*d+d-X*b/(h*(be-d))
zero(r0.LC().subs(w0, sol), "column w0")
assert S.cancel(r0.LC().diff(w0)) != 0
zero(r1.LC().subs(w0, sol)-c*X*(b-be*h)/(h**2*(d-be)), "column b")
zero((a*b-h**2*d*be).subs(a, rels[a]).subs(b, be*h), "column contradiction")

# In a rational ratio, the identities in Section 5 follow successively.
W0, U0, V0 = S.symbols("W0 U0 V0")
dyn = {u: w+U0, v: w+V0}
poly = S.Poly(S.expand((w*(G+d*w)-K*(F+be*K)).subs(dyn)), w)
zero(poly.nth(0)-X*(y-be*X), "rational ratio")
zero(poly.nth(2)-(V0-U0+d-be-X), "coincident diagonals")
zero(poly.nth(1).subs({y: be*X, q: b*X})+X*(b+U0+be), "ratio shift")
zero((w*P-F*G+a*d*w**2+b*be*K**2).subs(bal), "exchange")
print("Section 5: column independence and the rational row obstruction")

# Eliminate the last row with mu^2=mu*f_a=mu*t_a=0.
mu = S.symbols("mu")
ka = S.Matrix(2, 2, S.symbols("k0:4"))
ca = S.Matrix(1, 2, S.symbols("c0:2"))
ta = S.Matrix(1, 2, S.symbols("t0:2"))
fa = S.Matrix(2, 1, S.symbols("f0:2"))
ga = S.Matrix(2, 1, S.symbols("g0:2"))
lh = (ca+ta*ka)/w+mu*ca*ka/(r*w**2)
delta_coeffs = (fa*ca+mu*ga*ca/w+
                (ga*ca+fa*ta)*ka+
                (ga*ta+mu*ga*ca/(r*w))*ka**2)


def quotient_check(M, name):
    for e in M:
        zero(e.subs(mu, 0), name)
        zero(e.diff(mu).subs(mu, 0).subs({x: 0 for x in list(fa)+list(ta)}), name)


quotient_check(ca+ta*ka-w*lh+(mu/r)*(lh*ka+mu*lh/w), "bottom reduction")
quotient_check(w*(fa*lh+ga*(lh*ka+mu*lh/w))-delta_coeffs,
               "top reduction")
pa, pb = S.symbols("p0 p1")
ka = S.Matrix([[0, pa], [pb, 0]])
var = S.Matrix([[1, -(1+pa)/(1+pb)], [-(1+pb)/(1+pa), 1]])
res = (S.eye(2)-ka).inv()
matrix_zero(e.T*res*var, "row")
matrix_zero(var*res*e, "column")
G0 = 1-(1-pa*pb)/2*(1/(1+pa)+1/(1+pb))
zero(S.trace(ka.inv()*var)/2+G0/(pa*pb), "product variation")
print("Sections 6-7: active equation modulo the stated ideal and row constraints")

# Reciprocal sheets and the two secular denominators.
R0 = G+b*K+d*w-Z*(F+a*w+be*K)
Dp = P+d*F+a*G+2*a*d*w
Dk = w*P+be*K*G+b*K*F+2*b*be*K**2
M, N, E = S.symbols("M N E")
Cp = r**2/C
comb = ((1-C)*M/(N+E*C)-(C/r)*(1-Cp)*M/(N+E*Cp))/(1-C/r)
den = (N**2+N*E*(C+Cp)+E**2*r**2)/M
num = (1+r)*N+E*(C+Cp+r-r**2)
zero(comb-num/den, "sheet average")
for M, N, E, mult, dp, nd in [(F, F+a*w, be*K, d, Dp, -a*R0/d),
                              (G, G+b*K, d*w, be*K, Dk, r*R0)]:
    den = (N**2+N*E*P/B+E**2*r**2)/M
    num = (1+r)*N+E*(P/B+r-r**2)
    zero(balance(den*mult-dp), "factor denominator")
    zero(balance(num-den-nd), "factor difference")

zero(C/(r**2*B*(1-C/r))-(r-C)/(r*(B*(C+Cp)-2*r*B)), "lambda")
zero((B*(Cp-C))*(r-C)-(B*(C+Cp)-2*r*B)*(r+C), "sheet difference")
zero(balance(G*(F-2*be*K*k)-w*W-J0), "first diagonal")
zero(balance(F*(G-2*d*w*p)-w*W+J0), "second diagonal")
zero(balance((b*K-r*d*w)*(-a/r)*(w+gam*K)-J0), "cancellation")
zero(balance(F*G-w*(P-2*r*B)-a*d*(w+gam*K)**2), "edge identity")
zero(balance(F*G-(a/r)*(w+gam*K)*(b*K+r*d*w)-w*(P-2*r*B)),
     "first diagonal after addition")
zero(balance(G*F-d*(w+gam*K)*(a*w+r*be*K)-w*(P-2*r*B)),
     "second diagonal after addition")

m0, m1, ww, gm, kk = S.symbols("m0 m1 ww gm kk")
Fk, Gk = (w-ww)*(w+m0), (w-ww)*(w+m1)
zero((Fk*Gk-a*d*(1+gm)**2*(w-ww)**2-w*(w-ww)**2*(w+m0+m1))
     .subs(m1, a*d*(1+gm)**2/m0), "common root")
zero(((b*kk+d*ww-Z*(a*ww+be*kk))-(r-1)*d*(gam*kk-ww))
     .subs(ww, -gam*kk).subs(b, r**2*d*be/a), "nonzero R at common root")
zero((Dk-w*Dp-w*((be-a)*G+(b-d)*F)).subs({X: 0, a: r*be, b: r*d}),
     "coincident gamma")
print("Sections 8-9: odd term, both sheets, cancellation and common-root tests")

# Residual gauge and a third-column obstruction.
eta, ell, U1, V1, T0, xi = S.symbols("eta ell U1 V1 T0 xi")
alpha = S.Symbol("alpha")
gauge = S.Matrix([[0, m0/w+ell/w**2], [0, 0]])
matrix_zero(gauge*MA.subs(X, 0)-S.diag(b*(m0+ell/w), 0), "left A")
matrix_zero(gauge*MB.subs(X, 0)-S.diag(d*(m0+ell/w), 0), "left B")
matrix_zero(gauge*MC.subs(q, 0)-S.Matrix([[0, -(m0+ell/w)*v], [0, 0]]),
            "left C")
zero((-(m0+ell/w)*v-eta*(G-F)).subs({v:w+V1, u:w+V1+U1, q:0})
     .subs({m0:eta*U1, y:-U1*V1, ell:0}), "metric, ell zero")
zero((-(m0+ell/w)*v-eta*(G-F)).subs({v:w, u:w+U1, q:0})
     .subs({m0:eta*U1, ell:-eta*y}), "metric, ell nonzero")

F0 = (w+V1)*(w+U1)
pt = a*w*(1+C/r)/F0
kt = b*(1+C/r)/(w+V1)
mt = S.Symbol("Mshift")
eqI = b/r*(pt+C)-V1*(1+kt)-L*(1+pt)-mt*w*(kt-pt)
eqII = b*(1-C)-V1*(kt+C)-L*(pt+C)-mt*w*(kt-pt)
line = b*(1-mt)*(w+U1)+a*(b/r+b+V1+mt*w)
for expr, root in [(eqI, -V1-b), (eqII, -V1-b-b/r)]:
    zero(expr.subs({C:-r, L:root}), "third column at -rho")
    zero(expr.subs({C:0, L:root})*F0/w-line, "third column at zero")
zero(line.subs({mt:b/(b-a), U1:(b-a)*(b/r+b+V1)/b}), "linear solution")
zero((U1-((a-b)*(w0+V1)/b-U1*V1/w0)).subs(U1, (a-b)*w0/b),
     "generator identity")

Ft = S.Symbol("Ft")
pt = a*w*(1+C/r)/Ft
kt = b*(1+C/r)/w
X0, X1 = (pt+C)/(1-C), (kt+C)/(1-C)
pol = Ft*C-a*b*(1+C/r)**2
zero(1+(1+1/r)*X0-w*X1/b-pt/r, "pole simplification 1", pol, C)
zero((1-C)*pt/(r*w)-(1+1/r)*pt/w+C/b, "pole simplification 2", pol, C)
B0, A0 = -U1/(r*y), 1/(h*w0)-1/b
lhs = -(1+X1)/b+B0*X0+X0/(r*w)+1/(h*w0)+(1+X0)/w
zero(lhs-A0-B0*X0-pt/(r*w), "full variation", pol, C)
trial = A0*(1-C)+B0*(pt+C)+(1+1/r)*pt/w-C/b-L*(1+pt)-mt*w*(kt-pt)
zero(trial.subs(C, -r)-((1+r)*A0-r*B0+r/b-L), "formal evaluation")
ident = (A0-L)*Ft+(B0-L)*a*w+(1+1/r)*a-mt*(b*Ft-a*w**2)
zero(trial.subs(C, 0)*Ft-ident, "constant evaluation")
poly = S.Poly(S.cancel(ident.subs(Ft, (w+U1)*w-y)), w)
zero(poly.nth(0)+y*poly.nth(2)-a*(1+1/r+y*mt), "determine Mshift")
zero((poly.nth(1)-U1*poly.nth(2)).subs(
    {mt:-(1+1/r)/y, L:U1/y}), "linear condition")
zero(trial.subs({C:-r, L:U1/y})-((1+r)/(h*w0)-1/b), "contradiction")
print("Sections 10-13: lower-order residual and both third-column tests")

# Section 14. Build both full physical rate triples and rotate the double phase.
s = S.Symbol("s")
Gex = (s+3)**2
Fex = (s+S.Rational(5, 4))*(s+3)-S.Rational(3, 20)
l0, l1 = S.solve(Fex.subs(s, -s), s)
assert 0 < l0 < S.Rational(6, 5) < 3 < l1
p0 = (l1-S.Rational(6, 5))/(l1-l0)
p1 = 1-p0
rat = S.Rational


def excheck(first, targets, returns, metric, forward, backward, Ftag, Gtag):
    P0 = S.diag(1, *metric)
    U0 = S.Matrix([[0, *targets], [returns[0], 0, 0], [returns[1], 0, 0]])
    D0 = (P0.inv()*U0.T*P0/2).applyfunc(S.simplify)
    Q0 = -S.diag(*[(S.simplify(t)) for t in (U0+D0)*S.ones(3, 1)])
    n = S.Matrix([0, targets[1], -targets[0]])
    z1 = P0.inv()*S.Matrix([0, *targets])
    z1 = z1/(U0*z1)[0]*sum(targets)
    H = S.Matrix.hstack(S.Matrix([1, 0, 0]), z1, n).applyfunc(S.simplify)
    U, D, Q = [((H.inv()*M*H).applyfunc(S.simplify)) for M in (U0, D0, Q0)]
    x0, x1, x2 = [s-Q[i, i] for i in range(3)]
    zero(x2-(s+3), "example w")
    zero(U[0, 1]-forward[0], "example a")
    zero(U[1, 0]-forward[1], "example b")
    zero(D[1, 0]-backward[0], "example d")
    zero(D[0, 1]-backward[1], "example beta")
    zero(Q[1, 2] if first else U[2, 0], "example chi")
    zero(S.simplify(x0*x2-D[0, 2]*U[2, 0]-Ftag), "example F")
    zero(S.simplify(x1*x2-Q[1, 2]*Q[2, 1]-Gtag), "example G")
    cur = (U0+D0)*S.ones(3, 1)
    pi = S.Matrix([[1]+[S.simplify((U0[0, i]+D0[0, i])/cur[i]) for i in (1,2)]])
    return S.simplify((pi*(U0-D0)*S.ones(3, 1))[0]/sum(pi))


j0 = excheck(True, [rat(2,3), rat(1,3)], [1,2], [rat(1,6)]*2,
             [1,rat(4,3)], [rat(5,3),rat(1,5)], Fex, Gex)
j1 = excheck(False, [rat(4,3)*p0,rat(4,3)*p1], [5*l0/6,5*l1/6],
             [4*p0/l0,4*p1/l1], [rat(4,3),1], [rat(1,5),rat(5,3)], Gex, Fex)
assert j0 == j1 and j0 > 0
print("Section 14: exact exchange of the two rate models, common current", j0)
print("Polynomial checks passed:", zero_count)
