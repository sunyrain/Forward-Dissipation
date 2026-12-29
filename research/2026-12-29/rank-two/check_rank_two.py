"""Exact algebraic checks for the rank-two paper. Requires Python and SymPy.
The assertions do not prove continuation, curve selection, or the model inputs.
"""
import sympy as S

def zero(expr):
    assert S.cancel(expr) == 0, S.factor(expr)

x, p, h, z, r, s = S.symbols("x p h z r s")
y, Y, m, n, a, g, d, u, v, C = S.symbols("y Y m n a g d u v C")
# Here p is rho in the homogeneous comparison.
def W(x, y):
    return (1-x)*(1-y)*(1/(x*y)-1/p)
def L(x):
    return (p-x**3)/(x**2*(1+x)*(x+p/x))
zero(S.diff(W(x,y),y).subs(y,-x)/W(x,-x)-L(x))
zero(L(x).subs(p,x**2)-(1-x)/(2*x*(1+x)))
# Simple eigenvalue of a nearly diagonal T. Variation of the leading
# log passage root with respect to the last entry, per unit row-column product.
t0=x/(1-x)
t1=-x/(1+x)
zero(1/((t0-t1)**2*t0*(1+t0))*(-x)/(1+x)**2
     +(1-x)**4/(4*x**2))
zero((1-x)**4/x**2/W(x,-x)**2-
     p**2*(1-x)**2/((1+x)**2*(x+p/x)**2))
print("off-diagonal response, leading log-root response and quadratic weight OK")

# The nonhomogeneous two-sheet rational identity. Only uv occurs in
# the dispersion polynomial, so eliminate v before testing.
b=p*d*g
bt=a*g/p
v0=(a+bt*C)*(b+d*C)/(u*C)
cp=p**2/C
P=lambda X:(a+bt*X)/u
K=lambda X:(b+d*X)/v
G=lambda X:(K(X)*(1+P(X))/(1+K(X))+P(X)*(1+K(X))/(1+P(X)))/2
Z=p*d/a
Dp=(u+a)*(v+d)-b*bt
Dk=(u+bt)*(v+b)-a*d
R=v+b+d-Z*(u+a+bt)
formula=a*R/2*(1/Dp-g/Dk)
zero(((G(C)-C/p*G(cp))/(1-C/p)-formula).subs(v,v0))
zero((K(C)*(1+P(C))**2-P(C)*(1+K(C))**2-
      (K(C)-P(C))*(1-C)).subs(v,v0))
print("unequal phase tests and two-sheet rational factor OK")

def test_regular():
    # r=s+c. Interpolation at x^2=p, r=2x. Normalize L=1.
    c=p/h+h
    M,N,A1,A2=S.symbols("M N A1 A2")
    H=M*s+N
    E=A1*s+A2*s**2-h*N
    F=s*(s+c)-E
    def crit(e):
        return S.Poly(S.rem(S.expand(e.subs(s,2*x-c)),x**2-p,x),x).all_coeffs()
    eqs=crit((1+x)*H-(1-x)*s)+crit(E+x*H)
    mat,rhs=S.linear_eq_to_matrix(eqs,[M,N,A1,A2])
    zero(mat.det()**2-16*((c*c-4*p)*(p-1))**2)
    sol=S.solve(eqs,(M,N,A1,A2),dict=True)
    assert len(sol)==1
    sub=lambda e:S.factor(e.subs(sol[0]))
    V=sub(E+x*H)
    U=sub(F-x*H)
    vals=lambda e:S.factor(e.subs(s,-p-1-c).subs(x,-1))
    zero(vals(V)-(h+1)*(3*h*p+h+p**2+3*p)/(2*h))
    zero(vals(U)-(p-h)*(1+h)*(p-1)/(2*h))
    H0=sub(H).subs(s,-c)
    E0=sub(E).subs(s,-c)
    zero(H0-((1+p)*c+4*p)/(p-1))
    zero(E0-2*p*(p-h*h)/(h*(p-1)))
    zero((1-p)*E0+2*p*H0-4*p**2*(h+1)**2/(h*(p-1)))
    print("two-edge interpolation and two double poles OK")
test_regular()

def test_resonant():
    # At r=0 both E and H vanish. Divide E,H by r and scale L=1.
    c=z**2/h+h
    B=(2*z-c)*(1-z)/(2*z*(1+z))
    A=-h*B+(h-z)*B*(r-c)/(2*z-c)
    zero(A.subs(r,c)+h*B)
    zero(A.subs(r,2*z)+z*B)
    zero((1+z)*2*z*B-(1-z)*(2*z-c))
    col=(A+x*B).subs({x:-1,r:-1-z**2})
    row=(r-c-A-x*B).subs({x:-1,r:-1-z**2})
    zero(col+(z-h)*(h+1)*(z-1)/(2*h))
    zero(row+(h+1)*(h+z)*(z+1)/(2*h))
    print("coalescent pole case and final values OK")
test_resonant()
