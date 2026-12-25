"""Independent algebraic checks for the examples. Run with assertions enabled."""
from itertools import product
from pathlib import Path
import sympy as S
from sympy import Matrix, Rational as R
from models import rates, initial, I, ONE, jets
from recover import s, y, solve, read

z, x, p = S.symbols('z x p')


def polynomial(U, Q, D, eta, other):
    # Eliminate the product of the two selected roots. No observations enter.
    v = 4
    A = s*I-Q
    delta = S.expand((A-U/z-z*D).det())
    F = S.factor(delta.coeff(z,0)+x*delta.coeff(z,1)
                 +(x**2-2*v)*delta.coeff(z,2))
    assert S.cancel(F.subs(x,z+v/z)-delta) == 0
    disc = S.discriminant(F, x)
    assert S.degree(disc,s) == 2 and S.discriminant(disc,s) != 0
    # The two roots of F in x are z_i+v/z_i. Their sum is tr(D^-1 A).
    T = S.trace(D.inv()*A)
    assert S.cancel(T+S.Poly(F,x).nth(1)/D.det()) == 0
    sigma = p*T/(p+v)
    W = U-p*D
    E = A-sigma*D
    G = S.cancel((p+v)**2 * (p*E.det()-W.det()))
    assert S.degree(G, p) == 4
    _, alpha = initial(U, Q, D, other)
    law = S.cancel((alpha*(E-(1-eta)*W).inv()*(eta*W)*ONE)[0])
    residual = S.cancel(y-law).as_numer_denom()[0]
    result = S.resultant(G, residual, p)
    assert result != 0
    return S.Poly(result, y).primitive()[1].as_expr(), G


def generic_witness(U, Q, D, G):
    W = U-p*D
    E = W.det()
    h = W.adjugate()[:,0]
    assert U.det() and S.discriminant(E,p) and E.subs(p,-4)
    vals = [S.resultant(E, r, p) for r in
            (h.row_join(D*h).det(), S.Poly(G,s).LC(), S.discriminant(G,s))]
    assert vals == [R(225,16), 45000, R(114965837142381905625,33554432)]
    print("Bidegree witness resultants", vals)
    weights = []
    K0, alpha = initial(U, Q, D, R(1,4))
    for lam, _, basis in sorted(U.T.eigenvects(), key=lambda a: int(a[0])):
        b = basis[0]
        weights.append(S.cancel((alpha*b)[0]*sum(b)/b.dot(b)))
    assert weights == [R(7,60), R(77,80)]
    assert sum(weights)+1 == R(499,240)
    print("One-flip weights at infinity", weights)


def aligned_formula(data, f):
    U,Q,D,eta,_ = data
    v, a = S.Integer(4), 1-eta
    w = U*ONE
    T = a+1/(a*v)
    trace = -eta/(2*a)-eta*(1/v-a*a)/(2*a*a*sum(w))*(w.T*(s*I-Q-T*U).inv()*w)[0]
    poly = S.Poly(f,y)
    assert S.cancel(trace+poly.nth(3)/(4*poly.nth(4))) == 0
    assert S.limit(trace,s,S.oo) == -R(1,3)
    assert 2*trace.subs(s,0)-1 == -R(8,7)


def alternating():
    # u_i = X +/- h, w_i = Y +/- k. Test the symbolic separation identity
    # and the two different large-s limits of the product of the two branches.
    X,Y,h,k,a = S.symbols("X Y h k a", positive=True)
    U2,W2 = X**2-h**2,Y**2-k**2
    D0 = (X+Y)**2-U2-W2
    assert S.factor(D0-(X*Y+U2*W2/(X*Y)) -
                    (h*h+k*k+X*Y-U2*W2/(X*Y))) == 0
    assert S.factor(D0-(X/Y*W2+Y/X*U2)-(X+Y)*(h**2/X+k**2/Y)) == 0
    u1,u2,w1,w2 = X+h,X-h,Y+k,Y-k
    L,M = s+u1+w1,s+u2+w2
    A,B = (u1/L+u2/M)/2,(w1/L+w2/M)/2
    V = U2/W2
    total = (L*M-u1*w2-u2*w1)/W2
    assert S.cancel(total-1-V-s*(s+2*X+2*Y)/W2) == 0
    m0 = 2*L*M
    A0, B0 = u1*M+u2*L, w1*M+w2*L
    assert S.cancel(A*m0-A0) == S.cancel(B*m0-B0) == 0
    def norm(c,d):
        return S.Poly(W2*c*c+c*d*(L*M-u1*w2-u2*w1)+d*d*U2,s)
    for aa, expected in ((0,X*Y/W2),(a,X/Y)):
        num, den = norm(A0,B0+aa*m0), norm(m0+aa*A0,aa*B0)
        assert num.degree() == den.degree() and S.cancel(num.LC()/den.LC()-expected)==0
    # A finite sample of nonhomogeneous networks, including equal escape rates.
    n = 0
    for u1,u2,w1,w2 in product(range(1,10), repeat=4):
        if u1*u2 <= w1*w2 or (u1==u2 and w1==w2):
            continue
        x, y0 = R(u1+u2,2), R(w1+w2,2)
        c, d = u1*u2, w1*w2
        assert (x+y0)**2-(c+d) > x*y0+c*d/(x*y0)
        assert (x+y0)**2-(c+d) > x/y0*d+y0/x*c
        n += 1
    print("Alternating-network separation inequalities", n, "rate quadruples")


def scalar_cases():
    # The folded pencil of a triangular two-state network has two affine lines.
    # The bands meet at their shared endpoint -9/4. The generator there flips
    # both signs, while each outer endpoint flips only one.
    U = Matrix([[1,R(8,5)],[0,1]])
    D = U.T/4
    Q = -S.diag(*((U+D)*ONE))
    M = s*I-Q-U/z-z*D
    a = z/4+1/z-R(5,4)
    assert S.cancel(M.det()-(s-a)*(s-a+2)) == 0
    assert [-R(9,4)-2, -R(1,4)-2, -R(9,4), -R(1,4)] == [
        -R(17,4),-R(9,4),-R(9,4),-R(1,4)]
    # A singular aligned network: two counted directions share a single rate mode.
    U = Matrix([[1,2],[2,4]])
    D = U/4
    Q = Matrix([[-1,1],[1,-1]])-S.diag(*((U+D)*ONE))
    A = s*I-Q
    w = U*ONE
    tau = S.cancel(1/S.trace(A.inv()*U))
    assert U.rank()==1 and tau.subs(s,0) == R(5,4)
    for eta in (R(1,2),R(3,4),R(4,5),R(1,4)):
        a = 1-eta
        T = a+1/(4*a)
        direct = eta*(tau-2*a)/(2*(R(1,4)+a*a-a*tau))
        trace = -eta/(2*a)-eta*(R(1,4)-a*a)/(2*a*a*sum(w))*(w.T*(A-T*U).inv()*w)[0]
        assert S.cancel(direct-trace)==0
        assert S.limit(trace,s,S.oo)==-eta/(2*a)
        if eta == R(3,4):
            assert S.limit(s*trace,s,0)!=0
        else:
            assert S.cancel(2*trace.subs(s,0)-1)==4*eta/(1-4*a)
    print("Touching bands, singular aligned matrix and return pole checked.")


def main():
    for label in ("aligned","directed"):
        data = rates(label)
        eta, v, f = solve(read(label+".txt"), verbose=False)
        assert eta == data[3] and v == 4
        held = [R(t) for t in (Path(__file__).with_name(label+'.txt')).read_text(encoding='ascii').splitlines()]
        assert len(held)==49
        series = S.Rational(0)
        coeff = S.Poly(f, y).all_coeffs()
        for row in coeff:
            series = (S.Poly(series,s)*S.Poly.from_list(held[::-1],s)+S.Poly(row,s)).rem(S.Poly(s**49,s)).as_expr()
        assert series == 0
        print(label, "orders 32 through 48 pass out of sample")
        other, G = polynomial(*data)
        quotient = S.cancel(other / f)
        assert quotient.is_Rational and quotient != 0
        print(label, "the independent resultant equals the recovered polynomial up to scale")
        if label=="directed":
            generic_witness(*data[:3],G)
        else:
            aligned_formula(data, f)
    alternating()
    scalar_cases()
    print("All additional checks passed.")


if __name__=="__main__":
    main()
