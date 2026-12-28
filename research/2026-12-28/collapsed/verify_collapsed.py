"""Exact checks for Two gaps after a hidden state decouples. r is rho, g is gamma."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
import sympy as s
u,v,T,a,b,d,g,r,A,K,Z,h=s.symbols("u v T a b d g r A K Z h")
# beta=a*g/r; b=r*d*g.
be=a*g/r; b=r*d*g
B=d*be; P=u*v-a*d-b*be
E=P-2*r*B; Es=P+2*r*B
Dp=P+d*u+a*v+2*a*d
Dk=P+be*v+b*u+2*b*be
R=v+b+d-r*d/a*(u+a+be)
Ds=Dk-g*Dp

u0=a/h+h*be; v0=b/h+h*d
dd={u:u0,v:v0}
Up=u0+a+r*be; Vp=v0+b+r*d
Up0=u0+a+be; Vp0=v0+b+d
C0=Dp.subs(dd)/Up; C1=Dk.subs(dd)/Vp
m,n,N0=s.symbols('m n N')
c=m*Up+n-N0*Up0-(m-N0)*(u0+a+v0+d)
k=m*Vp+n+N0*Vp0-(m+N0)*(u0+be+v0+b)
m0,n0=(C0+C1),2*C0*C1
N00=C0-C1

M=s.Matrix([s.factor(val.subs({m:m0,n:n0,N0:N00})).as_numer_denom()[0]/aa for val,aa in [(c,a),(k,d)]]).jacobian([a,d])
T0=h*r*(1+h)*(g**2-g+1)+g*(h**3+r**2)
T1=(1+g**2)*h*r*(h+1)*(h+r)+g*(h**4*(r+1)+2*h**3*r+2*h*r**2+r**2*(r+1))
assert s.factor(M.det()-2*g*h*r**2*(g+1)**2*(h+1)**2*(h+r)*(r-1)*T0*T1)==0
print("Distinct tests. Linear determinant passed.")

e1={a:r*(r*g+h)/(r+g*h),d:1}
def fac(y):
 return s.factor(y.subs(e1))
tt=fac(Up0);U=fac(b+be);V=fac(a+d)
ep=s.factor(U-tt); ek=s.factor(V-tt)
rp=fac((b+be)/(b+r*be)); rk=fac((a+d)/(a+r*d))
qm=s.factor((ep*rp+ek*rk)/(ep-ek));qn=s.factor(-ep*ek*(rp+rk)/(ep-ek))
l0=s.factor(fac(a-r*d)*(1-g))
lead=s.factor(qm*l0/(2*r*fac(B))+fac(d-be)/(2*fac(B))*(1-h/r**2))
j0=s.factor(fac(a-r*d)*(-ek+g*ep)/(2*ep*ek))
c0=s.factor(qn*fac(E.subs(dd))/(r*fac(B))*j0)

S=fac(u0+v0); tr0=s.factor(U+V-tt)
B0=fac(B);B1=fac(be)
j1c=s.factor((1+1/r**2)/(2*B0)*(ep-B1*ek+S*(1-B1))+(ep-ek)*(ep+ek+S-tr0)/(2*B0*r**2))
j0c=s.factor(fac(a-r*d)/(2*r*B0)*(qn*(1-g)+qm*((1-g)*S+ep-g*ek)))
lin=s.factor(j0c+j1c)
disc=s.factor(lin**2-4*c0*lead)

def pcheck(expression):
 z=s.Poly(expression.as_numer_denom()[0],g,h,r)
 data={}
 from math import comb
 for (i,j,k),co in z.terms():
  for a0 in range(i+1):
   for b0 in range(z.degree(h)-j+1):
    for c0 in range(k+1):
      key=a0,b0,c0
      data[key]=data.get(key,0)+int(co)*comb(i,a0)*comb(z.degree(h)-j,b0)*comb(k,c0)

 assert all(v>=0 for v in data.values()) and any(k[1]==0 and v>0 for k,v in data.items())
 print("Positive expansion. Nonzero terms",sum(v>0 for v in data.values()))
z=s.factor(disc/((g-1)**2*(-h+r)**2*(-h**2+r)**2))
pcheck(z)
assert all(v>0 for v in s.Poly(z.as_numer_denom()[1],g,h,r).coeffs())
print("Common point. Discriminant passed.")
O=s.symbols("o")
evec=s.Matrix([-1,g])
H=s.Matrix([u0-O,O-v0])
y=s.symbols("y")
me=s.Matrix([y,-h*(g-1)-y])
qrow=s.Matrix([[g,1]])
D=s.diag(1/(r*g),g/r)
X=s.diag(g/r,1/(r*g))
Pa=s.diag(1,a/(d*r))
A=s.Matrix([[0,a],[b,0]])
Q=s.diag(1-y,g-y-h*(g-1))*(-r*(g+1)/(g*h+r))
L=A.inv()*Q
G=Pa*Q*A.inv()*Pa.inv()
eye=s.eye(2)
Pp=evec*evec.T
N=evec*me.T
S=me*me.T
Rb=N.T/r-N*D
Rc=Pp+S/r-N*L
Wb=(eye/r-X)*Pp+S*(eye/r-D)/r-N.T*D.inv()*L/r**2+G*N*D
Wc=-G*Pp+(eye/r-X)*N+N.T*(eye/r-D.inv()/r**2)+G*N*L-S*L/r
def simp(M):
 return M.applyfunc(lambda p:s.factor(p.subs(e1)))

y1=(g*r*(1-h)+r-h*h)/(r-h)
def yp(expr):
 return s.factor(expr.subs(e1).subs(y,y1))

target=g*(g-1)**2*(r-h)*(g*h-h+2*y)*(g*r*(h-1)+h**2+(r-h)*y-r)/(r**2*(g*h+r)*(g*r+h))
assert simp(qrow*Rb*qrow.T)[0]==0
assert s.factor(simp(qrow*Wb*qrow.T)[0]-target)==0
assert s.factor(yp(Wb[0,0]*Rb[1,1]-Wb[1,1]*Rb[0,0])+(g-1)**3*(g+1)*(r-h**2)/(r**2*(r-h)))==0
print("Double pole. Both products passed.")
