"""Finite checks for Hidden periods and selective recording of sparse forward passages.

Run python -I -B verify_embedding.py with SymPy installed. Exact arithmetic only.
The two-outcome observation test checks the reset algebra on a synthetic kernel.
It is not an assumed realization by a continuous-time physical counter.
"""

from fractions import Fraction as F
from itertools import product
import sympy as sp

R = sp.Rational


def normalized(xs):
    a = sp.Matrix(xs)
    return a / sum(xs)


def departure(u, d, o):
    return o - sp.diag(*list((u + d + o) * sp.ones(u.rows, 1)))


def balances(u, d, q, v, p):
    e = sp.ones(u.rows, 1)
    assert (p * u - v * d.T * p).applyfunc(sp.expand).is_zero_matrix
    assert (p * q - q.T * p).applyfunc(sp.expand).is_zero_matrix
    assert ((u + d + q) * e).applyfunc(sp.expand).is_zero_matrix
    for x in list(u) + list(d) + [q[i, j] for i in range(q.rows)
                                   for j in range(q.cols) if i != j]:
        assert x.is_nonnegative is True


def cyclic_rate(d, size, sigma, u):
    total = size + d - 1
    out = sp.zeros(total)
    for i in range(size):
        out[i, size] = u
    for i in range(size, total - 1):
        out[i, i + 1] = u
    out[total - 1, :size] = u * sigma.T
    return out


def small_rates(sigma, h):
    k = sigma.rows
    e = sp.ones(k, 1)
    p = sp.diag(*sigma)
    u = 2 * e * sigma.T + h * sp.diag(*range(1, k + 1))
    u[0, -1] += h
    v = 4 + h
    d = p.inv() * u.T * p / v
    o = (2 + 3 * h) * (e * sigma.T - p)
    q = departure(u, d, o)
    balances(u, d, q, v, p)
    return u, d, q, p, v


def exact_rank(a, expected):
    # A square minor proves full row rank. For the center the asserted
    # upper bound also follows from the repeated cluster rows.
    if expected == a.rows:
        assert a.det(method="domain-ge").expand() != 0
    else:
        assert a.rank() == expected


def embedding_check(d, k, perturbed, variable_metric):
    m = d + k - 1
    sigma = normalized([i*i for i in range(2, 2 + k)])
    sigma_x = sigma
    eta = R(1, 10**6) if perturbed else sp.Integer(0)
    delta = R(1, 100) if perturbed else sp.Integer(0)
    if variable_metric:
        assert k == 2 and perturbed
        sigma_x = normalized([(2 + eta)**2, 9])
    u, down, q, p, v = small_rates(sigma_x, eta)
    col = sp.ones(m, 1)
    pk = sp.ones(k, 1)
    masses = sigma.col_join(sp.ones(d - 1, 1)) / d
    metric = sp.diag(*masses)
    inc = sp.eye(m)[:, :k]
    if variable_metric:
        # Rotate the one-dimensional contrast to the old contrast.
        contrast = sp.Matrix([R(3, 2), -R(2, 3)])
        source = sp.Matrix([3 / (2 + eta), -(2 + eta) / 3])
        part = contrast * source.T * p
    else:
        part = sp.eye(k) - pk * sigma.T
    # Physical coordinates. These are the isometry and its weighted adjoint.
    t = col * sigma_x.T + sp.sqrt(d) * inc * part
    adj = p.inv() * t.T * metric
    assert (adj*t - sp.eye(k)).applyfunc(sp.expand).is_zero_matrix
    assert (t*pk - col).applyfunc(sp.expand).is_zero_matrix
    b = (sp.eye(m) - t*adj).applyfunc(sp.expand)
    center = cyclic_rate(d, k, sigma, 2)
    assert (b*center*b - center + 2*col*masses.T).applyfunc(sp.expand).is_zero_matrix
    up = (t*u*adj + (1-delta) * b * center * b).applyfunc(sp.expand)
    rev = (metric.inv() * up.T * metric / v).applyfunc(sp.expand)
    qbig = (t*q*adj - (R(5, 2) + 2*delta) * b).applyfunc(sp.expand)
    balances(up, rev, qbig, v, metric)
    for large, small in ((up, u), (rev, down), (qbig, q)):
        assert (large*t - t*small).applyfunc(sp.expand).is_zero_matrix
        assert (adj*large - small*adj).applyfunc(sp.expand).is_zero_matrix
    if perturbed:
        assert all(x.is_positive for x in up)
        assert all(qbig[i, j].is_positive for i in range(m)
                   for j in range(m) if i != j)
        exact_rank(up, m)
    else:
        assert up == center
        assert up * col == 2 * col
        assert rev * col == col / 2
        exact_rank(up, d)
    return int(perturbed) + int(variable_metric)

def matrix_product(letters, word):
    m = letters[0].rows
    out = sp.eye(m)
    for i in word:
        out *= letters[i]
    return out


def cyclic_lift_check(d, k):
    # Finite rational substochastic letters, an algebraic test of Section 3.
    m = d * k
    e = sp.ones(k, 1)
    E = sp.ones(m, 1)
    alpha = e.T / k
    phase = E.T / m
    base = (sp.eye(k) + e * alpha) / 2
    s = sp.zeros(d)
    for i in range(d):
        s[i, (i+1) % d] = 1
    letters = [
        sp.diag(*[R(1, i+2) for i in range(k)]) * base,
        base * sp.diag(*[R(i+1, 2*i+3) for i in range(k)])
    ]
    lifted = [sp.kronecker_product(s, a) for a in letters]
    kzero = sp.kronecker_product(s, base)
    assert phase * kzero == phase
    assert (base**k).applyfunc(lambda x: int(x.is_positive)) == sp.ones(k)
    tau, h = R(7, 5), R(97, 100)
    retained, retained_large = [], []
    for a, z in zip(letters, lifted):
        full = sp.diag(a, z)
        HH = tau * full * (sp.eye(m+k) - h * full).inv()
        assert HH * (tau*sp.eye(m+k) + h*HH).inv() == full
        retained.append(HH[:k, :k])
        retained_large.append(HH[k:, k:])

    for a in (letters[0], retained[0]):
        seq = [(alpha * a**i * e)[0] for i in range(2*k - 1)]
        hankel = sp.Matrix(k, k, lambda i,j: seq[i+j])
        assert hankel.det() != 0
    word_count = 0
    factor_count = 0
    for n in range(5):
        for word in product(range(2), repeat=n):
            expected = (alpha * matrix_product(letters, word) * e)[0]
            assert phase * matrix_product(lifted, word) * E == sp.Matrix([[expected]])
            assert (alpha * matrix_product(retained, word) * e ==
                    phase * matrix_product(retained_large, word) * E)
            word_count += 1
            for t in range(n+1):
                left = matrix_product(lifted, word[:t])
                right = matrix_product(lifted, word[t:])
                for b in range(d):
                    start = (b-t) % d
                    row = sp.zeros(1, m)
                    row[:, start*k:(start+1)*k] = alpha
                    inc = sp.eye(m)[:, b*k:(b+1)*k]
                    assert (row * left * inc * inc.T * right * E)[0] == expected
                    factor_count += 1
    return word_count, factor_count


def calibration_check():
    # Exact total-degree and differentiated Riccati check at two states.
    freq, level, offset, var = sp.symbols("s z b w")
    entries = list(sp.symbols("k0:4"))
    K = sp.Matrix(2, 2, entries)
    u = sp.Matrix([[3, 1], [2, 4]])
    d = u.T/4
    q = departure(u, d, sp.Matrix([[0, 1], [1, 0]]))
    eq = u + (q - freq*sp.eye(2))*K + d*K*K
    jac = sp.Matrix(list(eq)).jacobian(entries)
    det = jac.det().expand()
    num = jac.adjugate() * sp.Matrix(entries)
    assert (jac * num - det * sp.Matrix(entries)).applyfunc(sp.expand).is_zero_matrix
    denom_matrix = sp.eye(2) - R(9, 10)*K
    g = denom_matrix.det()
    f = (sp.Matrix([[R(2, 5), R(3, 5)]]) * K *
         denom_matrix.adjugate() * sp.ones(2,1))[0]
    def derivative_numerator(poly):
        return sum(poly.diff(x) * y for x, y in zip(entries, num))
    top = derivative_numerator(f)*g - derivative_numerator(g)*f
    bot = f*g*det
    level_eq = top + (2*var*freq - offset - level*freq) * bot

    def degree(poly):
        return sp.Poly(poly, freq, *entries).total_degree()
    assert degree(top) <= 7 and degree(bot) <= 8 and degree(level_eq) <= 9
    x = sp.symbols("x")
    L = 3 + x + 2*x**2
    F = -offset*freq + var*freq**2 + sp.log(L.subs(x, 1/freq))
    G = (x * F.diff(freq).subs(freq, 1/x)).cancel()
    assert (G - (2*var - offset*x - x**3*L.diff(x)/L)).cancel() == 0
    assert G.subs(x,0) == 2*var and G.diff(x).subs(x,0) == -offset
    grid = (1 + 4*2 + 2*2**2) * 2**(2*2**2) + 2
    assert grid == 4354
    return degree(top), degree(bot), grid

def reset_letters(r):
    # Synthetic two-outcome matrices W(t), observed short='S', long='L'.
    # c=(1/2,3/2), a(t)=((1+t)/2,(1-t)/2).
    # W_S(t)=r(1+t^2)c a(t); P(t)=Pi+rt(I-Pi); W_L=P-W_S.
    # All entries are strictly positive near t=0 for the tested r.
    # Return W and its derivative at 0, flattened row by row.
    pi = (F(1, 2),) * 4
    dh = tuple(r*x for x in (F(1,2), -F(1,2), -F(1,2), F(1,2)))
    short = tuple(r*x for x in (F(1,4), F(1,4), F(3,4), F(3,4)))
    dshort = tuple(r*x for x in (F(1,4), -F(1,4), F(3,4), -F(3,4)))
    long = tuple(x-y for x,y in zip(pi, short))
    dlong = tuple(x-y for x,y in zip(dh, dshort))
    assert min(short) > 0 and min(long) > 0
    return {"S": (short, dshort), "L": (long, dlong), "-": (pi, dh)}


def advance(data, letter):
    p0, p1, d0, d1 = data
    (a,b,c,d), (da,db,dc,dd) = letter
    return (p0*a + p1*c, p0*b + p1*d,
            d0*a+d1*c+p0*da+p1*dc, d0*b+d1*d+p0*db+p1*dd)


def score_check(r, length):
    letters = reset_letters(r)
    h = {"S": F(1), "L": -r/(1-r), "-": F(0)}
    local = r*r/(4*(1-r)**2)
    by_mask = {}
    count = 0

    def walk(word, state, score):
        nonlocal count
        if len(word) == length:
            prob = sum(state[:2])
            deriv = sum(state[2:])
            assert deriv == prob*score
            mask = tuple(x != "-" for x in word)
            totals = by_mask.setdefault(mask, [0,0,0])
            totals[0] += prob
            totals[1] += deriv
            totals[2] += prob*score*score
            count += 1
            return
        for sym, kernel in letters.items():
            extra = -h.get(word[-1:], F(0))*h[sym]/2
            walk(word+sym, advance(state,kernel), score+extra)
    walk("", (F(1,2),F(1,2),F(0),F(0)), F(0))
    for mask, (p,dp,info) in by_mask.items():
        adjacent = sum(a and b for a,b in zip(mask,mask[1:]))
        assert p == 1 and dp == 0 and info == adjacent*local
    assert count == 3**length and len(by_mask) == 2**length
    return len(by_mask), count


def budget_check(r, starts, budget):
    letters = reset_letters(r)
    measure = {"S": r, "L": 1-r}
    trigger = {"S": F(1), "L": r}
    factor = {"S": F(1), "L": -r/(1-r)}
    sig = {"S": F(1), "L": r}
    local = {x: factor[x]**2*r/(4*(1-r)) for x in measure}
    one_step = sum(measure[x]*trigger[x]*local[x] for x in measure)
    fire = r+(1-r)*r
    # Exact inverse-probability checks on one uncapped pair.
    mean = sum(measure[x]*measure[y]*trigger[x]*(sig[x]*sig[y]/trigger[x])
               for x,y in product(measure, repeat=2))
    second = sum(measure[x]*measure[y]*trigger[x]*(sig[x]*sig[y]/trigger[x])**2
                 for x,y in product(measure, repeat=2))
    assert mean == (r+(1-r)*r)**2
    assert second <= 4*r*r

    total = [F(0), F(0), F(0)]
    count = 0
    def walk(remaining, available, state, coinweight):
        nonlocal count
        if remaining == 0:
            prob = sum(state[:2])
            deriv = sum(state[2:])
            total[0] += coinweight*prob
            total[1] += coinweight*deriv
            total[2] += coinweight*deriv**2/prob
            count += 1
            return
        for x in measure:
            s = advance(state, letters[x])
            prob = trigger[x] if available else F(0)
            if prob < 1:
                omitted = advance(advance(s, letters["-"]), letters["-"])
                walk(remaining-1,available,omitted,coinweight*(1-prob))
            if prob > 0:
                for y in measure:
                    pair = advance(advance(s,letters[y]),letters["-"])
                    walk(remaining-1,available-1,pair,coinweight*prob)
    walk(starts, budget, (F(1,2), F(1,2), F(0), F(0)), F(1))
    from math import comb
    active = sum(comb(n,j)*fire**j*(1-fire)**(n-j)
                 for n in range(starts) for j in range(min(n+1, budget)))
    assert total == [F(1), F(0), active*one_step]
    return count


def main():
    pairs = [(2,2), (3,2), (4,3), (7,3), (9,4)]
    cases = 0
    for d,k in pairs:
        for variant in range(3 if k==2 else 2):
            embedding_check(d, k, variant>0, variant==2)
            cases += 1
    print("Embedding checks:", cases, "exact cases on (d,k) =", pairs)
    lifts = [cyclic_lift_check(*pair) for pair in [(2,2), (3,2), (2,3)]]
    print("Algebraic cyclic lifts: retained words =", sum(z[0] for z in lifts),
          "phase factorizations =", sum(z[1] for z in lifts))
    top, bot, grid = calibration_check()
    print("Clock check: example top/bottom degrees =", top, bot,
          "universal M=2 node bound =", grid)
    rates = [F(1,7), F(1,31)]
    checks = [score_check(r,7) for r in rates]
    print("Reset kernel: fixed schedules =", sum(z[0] for z in checks),
          "outcome words =", sum(z[1] for z in checks))
    count = sum(budget_check(r,4,budget) for r in rates for budget in (0,1,2,4))
    print("Reset kernel: adaptive histories =", count,
          "including caps, centering and inverse weights")
    print("PASS. Finite examples only. The reset test is a synthetic kernel.")


if __name__ == "__main__":
    main()
