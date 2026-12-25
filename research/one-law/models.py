"""Generate exact Taylor data by first-step conditioning, separately from the inversion.

Use python -B models.py to compare with the two supplied files.
With --write, replace the two synthetic input files in this directory.
"""
from pathlib import Path
import argparse
from sympy import Matrix, Rational as R, eye, ones, zeros, diag, kronecker_product

HERE = Path(__file__).resolve().parent
I = eye(2)
ONE = ones(2, 1)


def rates(label):
    if label == "directed":
        U = Matrix([[3, 2], [3, 8]])
        c, eta, other = R(25, 128), R(1, 2), R(1, 4)
    elif label == "aligned":
        U = diag(2, 5)
        c, eta, other = R(5, 4), R(2, 5), R(1, 2)
    else:
        raise KeyError(label)
    D = U.T / 4
    Q = Matrix([[-c, c], [c, -c]]) - diag(*((U + D) * ONE))
    return U, Q, D, eta, other


def initial(U, Q, D, z):
    # The non-Perron root is supplied only to initialize the forward calculation.
    h, = (U + z*Q + z*z*D).nullspace()
    basis = ONE.row_join(h)
    K = basis * diag(1, z) * basis.inv()
    alpha = basis.inv()[0, :]
    assert K*ONE == ONE and min(K) > 0 and U + Q*K + D*K*K == zeros(2)
    assert alpha*K == alpha and (alpha*ONE)[0] == 1 and min(alpha) > 0
    # The physical kernel is stochastic and minimal among nonnegative solutions.
    # A stochastic nonnegative solution must therefore be the physical one.
    return K, alpha


def jets(label, order=48):
    U, Q, D, eta, z = rates(label)
    K, alpha = initial(U, Q, D, z)
    a = 1-eta
    M = kronecker_product(I, Q+D*K) + kronecker_product(K.T, D)
    inverse = M.inv()
    ks = [K]
    factor = (I-a*K).inv()
    hs = [factor * eta*K]
    for n in range(1, order+1):
        g = sum((ks[j]*ks[n-j] for j in range(1, n)), zeros(2))
        rhs = ks[-1] - D*g
        x = (inverse * rhs.vec()).reshape(2, 2).T
        assert (Q+D*K)*x + D*x*K == rhs
        ks.append(x)
        h = eta*x + a*sum((ks[j]*hs[n-j] for j in range(1, n+1)), zeros(2))
        hs.append(factor*h)
    ans = [(alpha*h*ONE)[0] for h in hs]
    assert ans[0] == 1 and all((-1)**i*t > 0 for i, t in enumerate(ans))
    return ans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for label in ("directed", "aligned"):
        data = jets(label)
        text = "\n".join(map(str, data)) + "\n"
        f = HERE / (label+".txt")
        if args.write:
            f.write_text(text, encoding="ascii", newline="\n")
        assert f.read_text(encoding="ascii") == text
        print(label, "49 coefficients match, mean =", -data[1])


if __name__ == "__main__":
    main()
