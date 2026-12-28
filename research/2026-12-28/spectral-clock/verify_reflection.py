"""Finite exact checks for spectral reflection and the measurement designs.

Run python -I -B verify_reflection.py with SymPy installed.
"""

import sympy as s

Rat = s.Rational


def zero(expr):
    result = s.cancel(expr)
    assert result == 0, result


def reflection_checks():
    u, tau, v, r, d = s.symbols("u tau v r d", positive=True)
    z = 1 + tau*u
    reflect = (1/(v*z)-1)/tau
    # Scalar tilted spectrum with downward rate d.
    F = d*(v*z + 1/z - 1-v)
    zero(F.subs(u,reflect)-F)
    zero(reflect.subs(u,reflect)-u)
    zero(F.diff(u).subs(u,0) - tau*d*(v-1))
    zero(F.diff(u).subs(u,reflect.subs(u,0)) + v*tau*d*(v-1))
    bracket = reflect.diff(u)*(r+u)-r-reflect
    zero(s.limit(bracket,u,s.oo)-(1/tau-r))
    zero(s.limit(reflect.diff(tau),u,s.oo)-1/tau**2)
    zero(s.limit(reflect.diff(v),u,s.oo))
    # Linear independence of the reflected tangent identity in concrete cases.
    cases = [(2,1,0), (4,Rat(3,2),Rat(1,100)), (9,Rat(2,5),Rat(1,9))]
    for va,ta,ra in cases:
        sub = {v:va, tau:ta, r:ra, d:3}
        polys = [s.cancel(fun.subs(sub)*(1+ta*u)**4)
                 for fun in [reflect.diff(tau),reflect.diff(v),bracket*F,bracket*F**2]]
        coeffs = s.Matrix([[s.Poly(p,u).nth(i) for p in polys] for i in range(8)])
        assert coeffs.rank()==4
    return len(cases)


def degree_checks():
    x,y,z,a,b,c = s.symbols("x y s a b c")
    def det_poly(n, variable):
        U = s.Matrix(n,n, lambda i,j: 1 + ((i+1)*(j+2))%5 + int(i==j)*(4*n))
        D = U.T/3
        O = s.ones(n) - s.eye(n)
        Q = O - s.diag(*list((U+D+O)*s.ones(n,1)))
        q = Rat(97,100)+variable*Rat(3,2)
        return ((q*q*U + q*(Q-z*s.eye(n)) + D).det()).expand()

    count = 0
    for i,j in ((1,1),(1,2),(2,2),(2,3),(3,3)):
        A = det_poly(i,x)
        B = det_poly(j,y)
        assert s.Poly(A,x,z).total_degree() <= 2*i
        assert s.Poly(B,y,z).total_degree() <= 2*j
        pol = -A.diff(z)*B.diff(y)*y + B.diff(z)*A.diff(x)*x
        pol += ((a+2*b*z)*x*y-c)*A.diff(x)*B.diff(y)
        assert s.Poly(pol,x,y,z).total_degree() <= 2*i+2*j+1
        count += 1
    return count


def vandermonde_checks():
    # Exact interval moments with positive affine weights.
    count = 0
    for degree in range(2,11):
        nodes = [Rat(1+i*i,7) for i in range(1,degree+3)]
        for slope in (0,1,3):
            def moment(i,j):
                x,y = nodes[i:i+2]
                return ((y**(j+1)-x**(j+1))/(j+1)
                        +slope*(y**(j+2)-x**(j+2))/(j+2))
            mat = s.Matrix(degree+1,degree+1,moment)
            assert mat.det(method='domain-ge') > 0
            count += 1
    return count

def cyclic_check(d):
    # A physical nondirect example with 2d states and period d.
    U = s.Matrix([[0,4],[0,0]])
    D = s.Matrix([[0,0],[2,0]])
    Q = s.Matrix([[-11,7],[7,-9]])
    Kplus = s.Matrix([[0,Rat(5,8)],[0,Rat(1,2)]])
    Kminus = s.Matrix([[0,Rat(8,3)],[0,4]])
    S = s.zeros(d)
    for i in range(d):
        S[i,(i+1)%d] = 1
    n = 2*d
    U = s.kronecker_product(S,U)
    D = s.kronecker_product(S.T,D)
    Q = s.kronecker_product(s.eye(d),Q)
    Kplus = s.kronecker_product(S,Kplus)
    Kminus = s.kronecker_product(S,Kminus)
    assert U == 2*D.T and Q == Q.T
    alpha = s.kronecker_product(s.ones(1,d)/d,s.Matrix([[0,1]]))
    one = s.ones(n,1)
    assert alpha*U*one == s.zeros(1,1)
    assert (U+D+Q)*one == s.zeros(n,1)
    tau,h = 2,Rat(49,50)
    hp = tau*Kplus*(s.eye(n)-h*Kplus).inv()
    hm = tau*Kminus*(s.eye(n)-h*Kminus).inv()
    for k in (Kplus,Kminus):
        assert U + (Q-s.eye(n))*k + D*k*k == s.zeros(n)
    assert all(a>=0 for a in Kplus) and max(Kplus*one) < 1
    assert all(a>=0 for a in hp-hm)
    assert (hp-hm).rank()==d
    assert hp.rank()==hm.rank()==d
    lam = tau*Rat(1,2)/(1-h*Rat(1,2))
    ret = tau*4/(1-4*h)
    assert alpha*hp == lam*alpha
    assert alpha*hm == ret*alpha
    m = alpha*(hp-hm)
    for k in range(2*d):
        assert (m*one)[0] == (lam-ret)*lam**k
        m = m*hp
    return 2*d


def identity_at_larger_root():
    # A rational pair of matrix-resolvent generating functions.
    z = s.symbols("z")
    tests = 0
    for n1,n2 in ((1,2),(2,3),(3,4),(4,4)):
        data = []
        for index,n in enumerate((n1,n2)):
            vals = [Rat(2+n-i,2+n+index) for i in range(n)]
            den = s.prod(1-z*a for a in vals).expand()
            num = sum(s.cancel(den/(1-z*a)) for a in vals)/n
            moments = [sum(a**k for a in vals)/n for k in range(n1+n2)]
            data.append((vals, den, num, moments))
        (x,d1,numer1,m1),(y,d2,numer2,m2) = data
        numerator = s.expand(numer1*d2 - numer2*d1)
        full = s.Poly(s.expand(d1*d2*sum((a-b)*z**i for i,(a,b) in enumerate(zip(m1,m2)))),z)
        zero(numerator-sum(full.nth(i)*z**i for i in range(n1+n2)))
        zero(numerator.subs(z,1/x[0])-numer1.subs(z,1/x[0])*d2.subs(z,1/x[0]))
        tests += 1
    return tests


if __name__ == "__main__":
    print("Reflected tangent rank checks:",reflection_checks())
    print("Bivariate determinant degree pairs:",degree_checks())
    print("Positive interval-moment determinants:",vandermonde_checks())
    print("Nondirect period lifts for d = 1,...,8, quotient moments:",
          sum(cyclic_check(d) for d in range(1,9)))
    print("Generating-function comparisons:",identity_at_larger_root())
    print("PASS. Exact algebraic tests on finite examples only.")
