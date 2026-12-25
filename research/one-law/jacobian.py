"""Exact derivatives of the first seven observed moments at a two-state model."""
from sympy import Matrix, Rational as R, diag, zeros, symbols, kronecker_product
from models import rates, initial, I, ONE


def linearized(U, Q, D, eta, z, perturb, nmax=7):
    dU, dQ, dD, de = perturb
    K, alpha = initial(U, Q, D, z)
    inv = (kronecker_product(I, Q+D*K) + kronecker_product(K.T, D)).inv()

    def solve(Y):
        X = (inv * Y.vec()).reshape(2, 2).T
        assert (Q+D*K)*X+D*X*K == Y
        return X

    ks, ds, hs, gs = [K], [], [], []
    a = 1-eta
    factor = (I-a*K).inv()
    ans = []
    for n in range(nmax+1):
        if n:
            rhs = ks[n-1] - D*sum((ks[j]*ks[n-j] for j in range(1, n)), zeros(2))
            ks.append(solve(rhs))
        # Linearize the matrix quadratic coefficient by coefficient.
        kk = sum((ks[j]*ks[n-j] for j in range(n+1)), zeros(2))
        mix = sum((ds[j]*ks[n-j]+ks[n-j]*ds[j] for j in range(n)), zeros(2))
        rhs = ds[n-1] if n else -dU
        ds.append(solve(rhs-dQ*ks[n]-dD*kk-D*mix))
        if n == 0:
            da = alpha*ds[0]*(I-K+ONE*alpha).inv()
            assert da*ONE == zeros(1, 1) and da*(I-K) == alpha*ds[0]
        hs.append(factor*(eta*ks[n] + a*sum((ks[j]*hs[n-j]
                                              for j in range(1, n+1)), zeros(2))))
        kh = sum((ks[j]*hs[n-j] for j in range(n+1)), zeros(2))
        dkh = sum((ds[j]*hs[n-j] for j in range(n+1)), zeros(2))
        dkh += sum((ks[j]*gs[n-j] for j in range(1, n+1)), zeros(2))
        gs.append(factor*(de*ks[n]+eta*ds[n]-de*kh+a*dkh))
        ans.append(((da*hs[n]+alpha*gs[n])*ONE)[0])
    assert ans[0] == 0
    return Matrix(ans[1:])


def jacobian(nmax=7):
    a,b,c,d,r,p,v,h = pars = symbols("a b c d r p v h")
    U = Matrix([[a,b],[c,d]])
    P = diag(1,p)
    D = P.inv()*U.T*P/v
    Q = Matrix([[-r,r],[r/p,-r/p]]) - diag(*((U+D)*ONE))
    val = dict(zip(pars, [3,2,3,8,R(25,128),1,4,R(1,2)]))
    data = rates("directed")
    assert tuple(x.subs(val) for x in (U,Q,D,h)) == data[:4]
    cols = []
    for x in pars:
        cols.append(linearized(*data, tuple(y.diff(x).subs(val)
                                             for y in (U,Q,D,h)), nmax=nmax))
    return Matrix.hstack(*cols)


if __name__ == "__main__":
    J = jacobian()
    # Column 5 varies p. The other seven columns already give full rank.
    for ids, expected in (([0,1,2,3,4,6], 1), ([0,1,2,3,4,7], 32),
                          ([0,1,2,3,4,6,7], 42)):
        det = J[:len(ids),ids].det()
        residue = int(det.p) * pow(int(det.q), -1, 101) % 101
        assert residue == expected and det != 0
        print("Columns", ids, "determinant modulo 101 =", residue)
    print("Exact two-state Jacobian checks passed.")
