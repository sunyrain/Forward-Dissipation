"""Exact checks for Hidden-Offset.tex, using SymPy and no external datasets."""

from itertools import product
import sympy as sp

R = sp.Rational


def zero(expr):
    value = sp.cancel(expr)
    assert value == 0, value


def nilpotent_physical(vp, u, b, eps):
    # vp = v^(-1/2), b = uncounted 2->1 rate, eps = counted 2->1 rate
    P = sp.diag(b, vp*u)
    P = P / sp.trace(P)
    U = sp.Matrix([[0,u],[eps,0]])
    D = (vp**2*P.inv()*U.T*P).applyfunc(sp.cancel)
    O = sp.Matrix([[0,vp*u],[b,0]])
    Q = O - sp.diag(*list((U+D+O)*sp.ones(2,1)))
    assert (P*U-D.T*P/vp**2).applyfunc(sp.cancel).is_zero_matrix
    assert (P*Q-Q.T*P).applyfunc(sp.cancel).is_zero_matrix
    return U,D,Q


def physical_identities():
    p,u,b,e,x,s = sp.symbols("p u b e x s",positive=True)
    U,D,Q = nilpotent_physical(p,u,b,e)
    X = 1/x + p**2*x - 1 - p**2
    m = (1+p)*(u+b) + e*(1+p**3*u/b)
    lam = u*b + u*e*(2+p+2*p**2)
    zero(-sp.trace(U+D+Q)-m)
    zero((U/x+Q+x*D-s*sp.eye(2)).det() -
         (-u*e*X**2-lam*X+s*(s+m)))
    r,sx = sp.symbols("r sx")
    B = 1+2*p**2-p-r*(1+p)
    d = p**2-r*p
    logz = -(1-r*x)*X/(1+p*x)-(1-x)*d
    zero((-1/x+p**2*x)*logz+(1-x)*(1-p**2)*d-X*(X+B))
    return 3


def dotkernel(K, U,D,Q, s, dU,dD,dQ):
    # Independent implicit differentiation of the four physical equations.
    dK = sp.Matrix(2,2,sp.symbols("X0:4"))
    ident = sp.eye(2)
    assert (U+(Q-s*ident)*K+D*K*K).is_zero_matrix
    expr = dU+dQ*K+(Q-s*ident)*dK+dD*K*K+D*(dK*K+K*dK)
    A,b = sp.linear_eq_to_matrix(list(expr),list(dK))
    assert A.det()!=0
    result = sp.Matrix(2,2,list(A.inv()*b))
    assert expr.subs(dict(zip(list(dK),list(result)))).is_zero_matrix
    return result


def one_side(p, u, b, z, s, h, nu):
    alpha = sp.Matrix([[0,1]])
    tau = sp.Integer(1)
    J = sp.ones(2,1)
    I = sp.eye(2)
    v = 1/p**2
    m = (1+p)*(u+b)
    lam = u*b
    dtau = (p*p-h*p)*nu
    dv = v*(v-1)*dtau
    dp = -p*dv/(2*v)
    offset = -m*nu/((1+p)*lam)
    de = -b*nu
    dlam = -lam*(1+2*p**2-p-h*(1+p))*nu
    assert de>0
    # Choose derivatives of u,b to keep m fixed and realize dlam.
    target = sp.Matrix([-dp*(u+b)-de*(1+p**3*u/b),
                        dlam - u*de*(2+p+2*p**2)])
    du,db = sp.Matrix([[1+p,1+p],[b,u]]).inv()*target
    U,D,Q = nilpotent_physical(p,u,b,0)
    t = sp.Symbol('t')
    rates = nilpotent_physical(p+t*dp,u+t*du,b+t*db,t*de)
    dU,dD,dQ = [A.diff(t).subs(t,0) for A in rates]
    assert sp.trace(dU+dD+dQ)==0
    K0 = sp.Matrix([[0,1],[0,1]])
    K = sp.Matrix([[0,u*(1+p*z)/(s+(1+p)*u)],[0,z]])
    da = alpha*dotkernel(K0,U,D,Q,0,dU,dD,dQ)
    assert da*J==sp.zeros(1,1)
    dK = dotkernel(K,U,D,Q,s,dU,dD,dQ)
    inv = (I-h*K).inv()
    H = tau*K*inv
    dH = dtau*K*inv + tau*inv*(dK-(1-h)*dtau*K*K)*inv
    A = (alpha*H*J)[0]
    dA = (da*H*J+alpha*dH*J)[0]
    B = (alpha*H*H*J)[0]
    dB = (da*H*H*J+alpha*(dH*H+H*dH)*J)[0]
    return A, dA/A-s*offset, dB/B-2*s*offset, (offset,dv,dtau)


def physical_derivative_checks():
    count = 0
    pair_signals = 0
    for p,s,z in [(R(1,2),R(1),R(1,4)),(R(1,3),R(1,2),R(1,5)),
                  (R(2,3),R(3,2),R(1,8)), (R(3,5),R(1,3),R(1,6))]:
        u = R(1)
        X = 1/z+p*p*z-1-p*p
        b = s*(s+(1+p)*u)/(u*X-s*(1+p))
        assert b>0 and b!=u
        for h,root in product([R(1),R(99,100),R(49,50)],[z,1/(p*p*z)]):
            plus = one_side(p,u,b,root,s,h,-(1+p)*b)
            minus = one_side(p,b,u,root,s,h,-(1+p)*u)
            assert plus[:2] == minus[:2], (p,s,z,h,root,plus,minus)
            assert all(x!=y for x,y in zip(plus[-1],minus[-1]))
            count += 1
            if root==z:
                assert plus[2]!=minus[2]
                pair_signals += 1
    return count, pair_signals

def reduced(A):
    return A.applyfunc(sp.cancel)


def leading_value(expr, q):
    """Exact limit at q=0 via polynomial valuations, failing on an extra pole."""
    num, den = map(lambda x: sp.Poly(x, q), sp.fraction(sp.cancel(expr)))
    if num.is_zero:
        return sp.S.Zero
    (a,), la = num.terms()[-1]
    (b,), lb = den.terms()[-1]
    assert a >= b
    return sp.S.Zero if a > b else la/lb


def cubic_check(p, u, h, u11, u21, u22):
    # At a balanced endpoint set z=q^(-2), s=u(q+p/q-1-p).
    # Differentiate the PHYSICAL matrix equations twice before taking q->0.
    # No use of the two eigenvector coordinates of Sections 4-7.
    q = sp.Symbol("q", positive=True)
    s = u*(q+p/q-1-p)
    I, J = sp.eye(2), sp.ones(2,1)
    U, D, Q = nilpotent_physical(p,u,u,0)
    P = sp.diag(1,p)
    dU = sp.Matrix([[u11,0],[u21,u22]])
    dD = (p**2*P.inv()*dU.T*P).applyfunc(sp.cancel)
    dQ = -sp.diag(*list((dU+dD)*J))
    K = sp.Matrix([[0,1/q],[0,1/q**2]])
    assert reduced(U+(Q-s*I)*K+D*K*K).is_zero_matrix
    M = reduced(Q-s*I+D*K)
    L = reduced(M.inv())
    R2 = reduced((M+K[1,1]*D).inv())

    def solve(rhs):
        b1 = reduced(-L*rhs[:,0])
        b2 = reduced(-R2*(rhs[:,1]+K[0,1]*D*b1))
        A = b1.row_join(b2)
        assert reduced(M*A+D*A*K+rhs).is_zero_matrix
        return A

    dK = solve(dU+dQ*K+dD*K*K)
    ddK = solve(dQ*dK+dD*(K*dK+dK*K)+D*dK*dK)
    a = sp.Matrix([[0,1]])
    da = a*dK.subs(q,1)
    dda = a*ddK.subs(q,1)+da*dK.subs(q,1)
    assert da*J == dda*J == sp.zeros(1,1)
    B = reduced((I-h*K).inv())
    H = reduced(K*B)
    dH = reduced(B*dK*B)
    ddH = reduced(B*(ddK+h*dK*B*dK)*B)
    A = sp.cancel((a*H*J)[0])
    linear = sp.cancel(((a*dH+da*H)*J)[0]/A)
    quadratic = sp.cancel(((a*ddH+da*dH+dda*H)*J)[0]/A-linear**2/2)
    assert leading_value(linear/s**3, q) == 0
    measured = leading_value(quadratic/s**3, q)
    expected = -u21**2/u**5
    zero(measured-expected)
    return measured

def algebra_checks():
    c, h, l, s, x, y, v = sp.symbols("c h ell s x y v", positive=True)
    J = c/h-l
    zero(J*(-l-c/l-2*c/h)-2*c*(1-c/h**2)-(l*l-c)*(1+c/(h*l)))
    # Common-pole coefficient used in the rare-reading experiment.
    f = (v-s*(1+l)/x)/(s+x)
    zero((s+x)**2*(f-x*sp.diff(f,x))-(s+2*x)*v+s*(1+l)*(2*s/x+3))
    # The weighted comparison of the two hidden corrections.
    P = sp.Symbol("P")
    lam = x*y/(1+l)**2
    m = x+y
    d = x-y
    dotb = -m*d/((1+l)*lam)
    hidden = -y*(P-s*(1+l)/x)/(s+x)+x*(P-s*(1+l)/y)/(s+y)
    zero(dotb-hidden+d*(s+m)*(1+l+P)/((s+x)*(s+y)))
    # Signed two-branch product used in Section 5.1.
    z = sp.Symbol("z", positive=True)
    zz = 1/(c*z)
    X = 1/z+c*z-1-c
    a = 1+c-2*c/h
    zero(sum(1-h*t for t in (z,zz))+h/c*(X+a))
    zero(sum((1-h*t)*(1/t-1) for t in (z,zz))
         -h/c*((1+c/h)*(X+a)-2*c*(1-c/h**2)))
    return 5


def main():
    n = physical_identities()+algebra_checks()
    print(f"Cross-multiplied symbolic identities: {n} PASS")
    matches, signals = physical_derivative_checks()
    print(f"Physical first derivatives matched after offset: {matches} PASS")
    print(f"Physical positive-frequency pair signals nonzero: {signals} PASS")
    cases = [(R(1,2),R(1),R(99,100),R(1),R(1),R(1)),
             (R(2,3),R(2),R(1),R(0),R(3),R(0)),
             (R(1,3),R(3,2),R(49,50),R(2),R(1,2),R(0)),
             (R(3,5),R(1),R(97,100),R(1),R(0),R(2))]
    for params in cases:
        value = cubic_check(*params)
        print(f"Physical cubic coefficient {params}: {value} PASS")
    print("Exact SymPy checks passed; no statistical simulation or proof automation.")


if __name__ == "__main__":
    main()
