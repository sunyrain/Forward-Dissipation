"""Exact checks of the finite steps and mixed examples in Generic-Windows.tex."""
from math import gcd, lcm, prod

import sympy as sp


def correlations():
    """Exhaustive centered binary words. A selected test period is genuine."""
    tested = accepted = 0
    for p in range(4, 15):
        m = p//2
        bits = (1 << p)-1
        for mask in range(1 << p):
            count = mask.bit_count()
            c = [p*(mask & ((mask >> j) | ((mask << (p-j)) & bits))).bit_count()
                 - count**2 for j in range(p)]
            assert sum(c) == 0
            for r in range(1, m+1):
                tested += 1
                d = [c[r], *c[1:r]]
                if sum(d) or any(d[j] != d[-j] for j in range(1, r)):
                    continue
                if any(c[j] != d[j % r] for j in range(r+1, m+1)):
                    continue
                # A periodic covariance reaching its maximum is shift invariant.
                if any(d[j] > d[0] for j in range(1, r)):
                    continue
                if any(d[j] == d[0] and d != d[j:]+d[:j] for j in range(1, r)):
                    continue
                if p > m+r:
                    b = [sum(c[(k-j) % p] for j in range(r)) for k in range(p)]
                    assert b[:r] == [c[0]-d[0]]*r and b[m] == 0
                    assert sum(b[:r])+sum(b[m:m+r]) == 0
                assert c[r] == c[0]
                accepted += 1
    return tested, accepted


def lag_bounds():
    total = 0
    for q in range(4, 98):
        m = q//2
        for p in range(m+1, q+1):
            for r in range(p+1, 2*m+1):
                k, ell = r//2, (r+1)//2
                u = q-r
                assert 1 <= k <= ell <= m
                loss = max(0, u+1-k)+max(0, u+1-ell)
                assert loss == max(0, 2*q+2-3*r)
                assert p-gcd(p, r) > loss
                total += 1
    return total


def shift(p):
    return sp.Matrix(p, p, lambda i, j: int((int(i)+1) % p == int(j)))


def odd_roots():
    """Count excluded eigenvalues, then test minors modulo a cyclotomic polynomial."""
    count = minors = 0
    z = sp.Symbol("z")
    for r in range(5, 66, 2):
        m = r//2
        for p in range(m+1, r):
            common = lcm(p, r)
            valid = [k for k in range(p) if (r*k) % p]
            assert len(valid) == p-gcd(p, r) >= 2
            for k in valid:
                assert (2*k*(common//p)+common//r) % common
                count += 1
            if r <= 17:
                # Entries of p^2 B are exact polynomials in a primitive root.
                def entry(i, j):
                    return sum((z**(k % r)-1)*(p*int((i+k) % p == j)-1)
                               for k in range(-m, m+1))
                det = entry(0, 0)*entry(1, 1)-entry(0, 1)*entry(1, 0)
                poly = sp.Poly(det, z)
                assert not poly.rem(sp.Poly(sp.cyclotomic_poly(r, z), z)).is_zero
                minors += 1
    return count, minors


def passage(p, extra, seed):
    """A physical ring of p groups with a run of extra two-state groups.

    Jump directions depend on the residue. The targets use doubly stochastic
    2 by 2 transitions when both groups have size two. Reversal uses the
    transpose with the two uniform weights. Mixed corrections really occur.
    """
    n = p+extra
    d = [sp.Integer(2+(seed+i) % 3) for i in range(p)]
    ratio = [d[i]*(d[i-1]-1)/(d[i]-1) for i in range(p)]
    assert prod(ratio) == prod(d) > 1
    u = [x/(1+x) for x in ratio]
    v = [1-x for x in u]
    sizes = [1+(i < extra) for i in range(p)]
    lab = [j for j, size in enumerate(sizes) for _ in range(size)]
    groups = [[a for a in range(n) if lab[a] == i] for i in range(p)]
    cond, incidence = sp.zeros(p, n), sp.zeros(n, p)
    for a, i in enumerate(lab):
        cond[i, a], incidence[a, i] = sp.Rational(1, sizes[i]), 1
    stat = sp.ones(1, p)*cond/p
    h = sp.diag(*(sp.Integer(2+seed+j*(j+2)) for j in range(n)))
    fwd, rev, root = (sp.zeros(n) for _ in range(3))
    ix = []
    gamma = [sp.Rational(1, 2+i % 3) if i+1 < extra else 0 for i in range(p)]
    amp = [0]*p
    for i in range(p):
        j = (i+1) % p
        amp[i] = u[i]*gamma[i]/(1-v[i]*gamma[i-1]*amp[i-1])
        for x, a in enumerate(groups[i]):
            for y, b in enumerate(groups[j]):
                sign = 1 if x == y else -1
                weight = 1+sign*gamma[i]
                fwd[a, b] = u[i]*weight/sizes[j]
                rev[b, a] = v[j]*weight/sizes[i]
                root[a, b] = (1+sign*amp[i])/sizes[j]
                ix.append((a, b))
    assert (fwd+rev)*sp.ones(n, 1) == sp.ones(n, 1)
    assert stat*root == stat
    S = shift(p)
    delta = incidence*sp.diag(*(x-1 for x in d))*S*cond
    hat = root+delta
    for x in (root, hat):
        assert x == fwd+rev*x*x

    # Physical Taylor coefficients from the first-jump recurrence.
    dim = len(ix)
    jac = sp.zeros(dim)
    for col, (a, b) in enumerate(ix):
        z = sp.zeros(n)
        z[a, b] = 1
        y = z-rev*(z*root+root*z)
        for row, pos in enumerate(ix):
            jac[row, col] = y[pos]
    inverse = jac.inv()
    jets = [root]
    for k in range(1, n):
        middle = sum((jets[i]*jets[k-i] for i in range(1, k)), sp.zeros(n))
        rhs = rev*middle-h*jets[k-1]
        vals = inverse*sp.Matrix([rhs[z] for z in ix])
        x = sp.zeros(n)
        for z, val in zip(ix, vals):
            x[z] = val
        assert x-rev*(x*root+root*x) == rhs
        jets.append(x)

    bmat = sp.Matrix.hstack(*(x*sp.ones(n, 1) for x in jets))
    wmat = sp.Matrix.vstack(*(stat*x for x in jets))
    assert bmat.det()
    f = cond*bmat
    phi = incidence.T*bmat.T.inv()
    target = sp.diag(*(d[(i+1) % p]-1 for i in range(p)))
    assert f*phi.T == sp.eye(p)
    assert (target*f).rank() == p
    for k in range(1, n//2+1):
        kernel = wmat*root**(k-1)*bmat
        correction = kernel-f.T*S**k*f/p
        assert correction.rank() <= max(0, extra-k+1)
        if k == 1 and extra >= 2:
            assert correction.rank() > 0
        assert phi*kernel*phi.T == S**k/p
    U = phi*wmat*delta*root*bmat*phi.T
    V = phi*wmat*delta*hat*bmat*phi.T
    assert U == target*S**3/p
    assert V.det()/U.det() == prod(d)
    return n-1


def excess_bounds():
    """The two Gram alternatives and the rank-one endpoint in Theorem 3."""
    triples = 0
    for q in range(4, 101):
        m = q//2
        for p in range(m+1, q):
            D = q-p
            for r in range(p+1, q+1):
                triples += 1
                d, u = r-p, q-r
                loss = p-gcd(p, r)
                assert loss >= max(d, p-d, 2)
                t = (D+1)//2+3
                if d >= t-2:
                    # Set b=u, the most permissive possible rank of the error.
                    assert d < (t-1)*(loss-u)-u
                    assert d < (t-1)*(t-u)-u+t-1
                t = D+1
                if t <= m and d >= t-2:
                    assert u <= 1 and t-u == d+1
                    assert loss >= 2+u
    return triples


def gram_ranks():
    """Exact rank examples for (16), with a nonzero restricted Gram error.

    Within a longer shift, use consecutive basis vectors for the p directions
    and copy some of them to separated positions. The first t coordinates
    are omitted from V to avoid wrapping around. These are algebra tests,
    not proposed realizations of equal measurement laws.
    """
    cases = 0
    for t in range(2, 5):
        for extra in range(3):
            for more in range(2):
                d = max(1, extra*(t+1))
                p = max(t+extra+2, d+1)+more
                r = p+d
                S, W = shift(p), shift(r)
                Y = sp.eye(r)[:, :p]
                V = sp.eye(p)[:, t:]
                for j in range(extra):
                    Y[p+t+j*(t+1), t+j] = j+2
                for k in range(1, t+1):
                    assert Y.T*W**k*Y*V == S**k*V
                gram = V.T*(Y.T*Y-sp.eye(p))*V
                e = gram.rank()
                assert e == extra
                K = V*sp.Matrix.hstack(*gram.nullspace())
                ell = sp.Matrix.hstack(*(S**k*K for k in range(t))).rank()
                lhs = sp.Matrix.hstack(*(W**k*Y*V for k in range(1, t+1)))
                assert lhs.rank() == t*e+ell
                cases += 1
    return cases


def displacement():
    """Two shift recurrences in (17) and a cyclic determinant identity."""
    z = sp.Symbol("z")
    cases = 0
    for p in range(3, 11):
        S = shift(p)
        h = sp.Matrix([1+i*i for i in range(p)])
        b = S**2*h
        M = sp.eye(p)+h*b.T
        correction = sum(z**k*(b.T*(S.T)**k*h)[0] for k in range(1, p+1))
        coeffs = (S.T*M).charpoly().all_coeffs()
        det = sum(v*z**i for i, v in enumerate(coeffs))
        assert det == 1-z**p-correction
        assert correction.coeff(z, p-2) == b.dot(b)
        for d in range(1, p):
            r = p+d
            W, Y = shift(r), sp.eye(r)[:, :p]
            a, c = sp.eye(r)[:, -1]-sp.eye(r)[:, p-1], sp.eye(p)[:, 0]
            assert W*Y-Y*S == a*c.T
            err = [Y.T*W**k*Y-S**k for k in range(5)]
            for k in range(4):
                assert err[k+1] == err[k]*S+Y.T*W**k*a*c.T
                assert err[k+1] == S*err[k]-S*c*a.T*W**(k+1)*Y
            cases += 1
    return cases


def main():
    tries, accepted = correlations()
    print(f"Period test on {tries} binary-word cases. {accepted} pass the lag conditions.")
    print(f"Checked {lag_bounds()} pairs of central lags.")
    count, minors = odd_roots()
    print(f"Verified {count} root orders and {minors} nonzero cyclotomic minors.")
    print(f"Checked {excess_bounds()} period triples, {gram_ranks()} stacked Gram ranks, "
          f"{displacement()} shift pairs and 8 cyclic determinants.")
    examples = [(p, e, s) for p in range(3, 7)
                for e in range(1, p) for s in (0, 1)]
    orders = sum(passage(*args) for args in examples)
    print(f"Checked {len(examples)} mixed networks, {orders} matrix Taylor coefficients, "
          "the residue projections and both determinant factors.")


if __name__ == "__main__":
    main()
