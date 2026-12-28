"""Exact comparisons accompanying One-Fewer.tex. Requires SymPy."""
import sys
import sympy as s


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def lengths():
    counts = [0]*4
    for M in range(3, 10001):
        L = 2*M-3
        k = 1 if M == 3 else (M+1)//2
        require(M <= L, f"forward test at {M}")
        for i, (a, b, bound) in enumerate([
            (M, M, M), (M, M-1, k+M-1),
            (M, M-2, k+M-2+1), (M-1, M-1, max(2*M-3, 1+2*(M-2)))
        ]):
            require(a+b > L and bound <= L, f"size {M}, pair {a} {b}")
            counts[i] += 1
        require((M-1)+(M-2) <= L and M+(M-3) <= L, "remaining periods")
    print("PASS S8 lengths for M from 3 through 10000, boundary counts", counts)


def oblique_projections():
    # Weighted diagonal form. The probe row need not equal an entrance law.
    h, tau = s.Rational(9, 10), s.Rational(7, 5)
    for d in range(2, 19):
        m = d+1
        e = s.ones(m, 1)
        P = s.diag(*range(2, m+2))
        U = s.zeros(m)
        U[0, 1] = U[d, 1] = 5
        for i in range(1, d-1):
            U[i, i+1] = 5
        U[d-1, 0], U[d-1, d] = 2, 3
        W = s.eye(m)[:d, :]
        W[0, 0], W[0, d] = s.Rational(2, 5), s.Rational(3, 5)
        shift = s.zeros(d)
        for i in range(d):
            shift[i, (i+1) % d] = 1
        require(W*U == 5*shift*W, "left peripheral space")
        V = P.inv()*W.T
        proj = V*(W*V).inv()*W
        require(proj*proj == proj and W*proj == W and proj*V == V, "projector")
        probe = e.T*P
        H = -tau*proj/h
        y = (probe*H*e)[0]
        require(y < 0 and (probe*H*H*e)[0]/y == -tau/h, "retention ratio")
    print("PASS S4 weighted projections and calibration ratios in periods 2 through 18")


def nilpotent():
    tau, h = s.Rational(6, 5), s.Rational(9, 10)
    for d in range(2, 19):
        m = d+1
        e, Id = s.ones(m, 1), s.eye(m)
        U = s.zeros(m)
        for i in range(d):
            U[i, i+1] = 5+i
        D = U.T/4
        O = s.zeros(m)
        O[0, d] = O[d, 0] = 3
        Q = O-s.diag(*list((U+D+O)*e))
        alpha = (e-Id[:, 0]).T/d
        require(U**m == s.zeros(m), "nilpotent order")
        require((alpha*U**(m-2)*e)[0] > 0, "chain length")
        require(D[0, d-1] == 0 and (Q*D)[0, d-1] == 3*D[d, d-1], "reverse endpoint")
        proj = Id-Id[:, 0]*Id[0, :]
        X = s.Matrix.hstack(e, U*e, proj*e)
        A = s.Matrix.vstack(alpha, alpha*(Q+h*U), Id[d, :])
        require(X.rank() == A.rank() == 3, "three directions on each side")
        # Verify F U = H and the split row recurrence on a physical series.
        K, F = [U], [tau*Id]
        for n in range(2, 6):
            paths = [(j-1, n-2-j) for j in range(1, n-1)]
            K.append(Q*K[-1] + D*sum((K[j]*K[k] for j, k in paths), s.zeros(m)))
            F.append((Q+h*U)*F[-1]+D*sum((K[j]*F[k] for j, k in paths), s.zeros(m)))
        H = []
        for j in range(5):
            H.append(tau*K[j]+h*sum((K[k]*H[j-1-k] for k in range(j)), s.zeros(m)))
            require(F[j]*U == H[j], "physical factorization")
            if j:
                row, old = alpha*F[j], alpha*F[j-1]
                require(row[0]-Q[0, 0]*old[0] == 3*old[d], "row recurrence")
    print("PASS S6 nilpotent chains, fixed-return directions and five coefficients for d=2,...,18")


def three_ring():
    z, w, a, b, c, d, h, x = s.symbols("z omega a b c d h x")
    source = c + (-c/h-h*d)*x+d*x**2
    require(s.factor(source-(1-x/h)*(c-h*x*d)) == 0, "triangular source")
    r = s.resultant(z-w*x**2, z-w**2*x**2, x)
    norm = s.factor(s.resultant(r, w**2+w+1, w))
    require(norm == 9*z**4, "phase denominators")
    print("PASS S7 scaled source and conjugate denominator norm", norm)


def main():
    print("Python", sys.version.split()[0], "SymPy", s.__version__)
    oblique_projections()
    nilpotent()
    three_ring()
    lengths()
    print("Finite checks complete. Analytic claims require independent review.")


if __name__ == "__main__":
    main()
