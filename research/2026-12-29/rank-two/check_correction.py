"""Exact two-pole check for the elimination used on 28 December.
SymPy, no input files. Matrices are reconstructed from physical rates.
"""
import sympy as S
a,s=S.symbols('a s',real=True)
r=S.sqrt(2)
I=S.eye(2)
U0=S.Matrix([[0,1,1],[2+a,0,0],[2-a,0,0]])
D0=U0.T/4
O=S.Matrix([[0,0,0],[0,0,1],[0,1,0]])
ones=S.ones(3,1)
Q=O-S.diag(*((U0+D0+O)*ones))
M=S.Matrix([[1,0,0],[0,1/r,1/r],[0,1/r,-1/r]])
assert M.T*M==S.eye(3)
U,D,J3=[S.simplify(M.T*A*M) for A in (U0,D0,Q-s*S.eye(3))]
assert U[:,2]==S.zeros(3,1) and U.rank()==2
A,B,J=U[:2,:2],D[:2,:2],J3[:2,:2]
c,g,f,t=U[2,:2],D[:2,2],J3[:2,2],J3[2,:2]
w=-J3[2,2]
M0=f*c*A.inv()
chi=S.trace(M0)
assert w==s+S.Rational(17,4) and chi==-a**2/2
Dstar=A.inv()*B
Qeff=J+M0
RB=g*t-f*c*Dstar
RC=g*c+f*t-M0*(Qeff+w*I)
Btrue=(A+f*c/w).inv()*(B+g*t/w)
Ctrue=(A+f*c/w).inv()*(J+(g*c+f*t)/w)
def eq(X,Y):
    assert all(S.cancel(x)==0 for x in X-Y)
for label,true,base,R in [('B',Btrue,Dstar,RB),('C',Ctrue,A.inv()*Qeff,RC)]:
    old=base+A.inv()*R/(w+chi)
    corrected=base+A.inv()*(w*I+M0).inv()*R
    eq(true,corrected)
    err=(true-old).applyfunc(S.factor)
    expected=S.zeros(2)
    if label=='B': expected[1,1]=a**4/(8*w*(w+chi))
    else: expected[1,0]=-a**4/(4*r*w*(w+chi))
    eq(err,expected)
    assert err.subs({a:S.Rational(1,2),s:1})!=S.zeros(2)
    print(label,'difference at a=1/2 and s=1:',err.subs({a:S.Rational(1,2),s:1}))
print('Both matrix denominators verified symbolically for every parameter.')
print('The discrepancy starts at degree four.')

# Check the noncommuting inverse factor and the kernel dimension.
a00,a01,a10,a11,f0,f1,c0,c1,w0=S.symbols('a00 a01 a10 a11 f0 f1 c0 c1 w0')
G=S.Matrix([[a00,a01],[a10,a11]])
row=S.Matrix([[c0,c1]])
col=S.Matrix([f0,f1])
T=col*row*G
t0=S.trace(T)
eq(T*T,t0*T)
eq((w0*I+T)*((w0+t0)*I-T),w0*(w0+t0)*I)
g0=S.symbols('g0',nonzero=True)
k=S.diag(1/g0,g0)
D=G.T-G*k
coords=[a00,a01,a10,a11]
L=S.Matrix(list(D)).jacobian(coords)
eq(S.Matrix([[0,1],[g0,0]]).T,S.Matrix([[0,1],[g0,0]])*k)
assert S.factor(L.extract([0,1,3],[0,2,3]).det())==-(g0-1)**2/g0
print("General rank-one inverse and rank-three linear test verified.")
