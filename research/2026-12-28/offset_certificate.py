"""Rational verification of the finite-shift comparison in Clock-Offsets.tex."""
from fractions import Fraction as F


def ceiling(x):
    return -(-x.numerator // x.denominator)


def exp_negative_upper(x):
    # Positive partial sum for exp(x), then reciprocate.
    value = term = F(1)
    for k in range(1, 301):
        term *= x/k
        value += term
    return 1/value


def absorbed(q, eta, steps):
    """Probability of absorption after at most n jumps, as exact fractions."""
    p = 1/(1+q)
    forward = p
    lower = q*p
    hit = eta*p
    miss = (1-eta)*p
    row, cdf = [F(1)], [F(0)]
    for _ in range(steps):
        new = [F(0)]*(len(row)+1)
        cdf.append(cdf[-1]+hit*row[0])
        for state, mass in enumerate(row):
            new[state+1] += lower*mass
            if state:
                new[state-1] += forward*mass
            else:
                new[0] += miss*mass
        row = new
    assert sum(row)+cdf[-1] == 1
    return cdf


def poisson_bracket(x, cdf):
    """Enclose mean of cdf[N] at a Poisson(x) jump count, including all tails."""
    weight, total, numerator = F(1), F(1), F(0)
    for j in range(1, len(cdf)):
        weight *= x/j
        total += weight
        numerator += cdf[j]*weight
    m = len(cdf)
    assert 0 <= x < m+1
    tail = weight*x/m/(1-x/(m+1))
    unit = 10**20
    return (F((unit*numerator)//(total+tail), unit),
            F(ceiling(unit*(numerator+tail)/total), unit))


def bounds(eta, q, mu, step, cells=48, steps=112):
    state_cdf = absorbed(q, eta, steps)
    rate = (1+q)/(mu*eta*(1-q))
    table = [poisson_bracket(rate*t*step, state_cdf) for t in range(cells+1)]
    assert max(hi-lo for lo, hi in table) <= F(2, 10**20)
    return table


def max_difference(first, second):
    return max(abs(first[1]-second[0]), abs(first[0]-second[1]))


def bin_bracket(table, k):
    return table[k+1][0]-table[k][1], table[k+1][1]-table[k][0]


def likelihood_size(p, q):
    # The monotone LR test for the endpoints p > q controls both actual errors.
    assert p > q > 0
    value = term = F(1)
    for k in range(1, 9):
        term *= F(7, 3*k)
        value += term
    assert value > 10
    return ceiling(F(28, 3)*(p+q)/(p-q)**2)


def sharpened(left, right, M, step, delta, rho, beta0, r, hidden):
    a = len(left)-1
    assert len(right) == a+1 and a < M
    # Tests using just threshold 2 or the group of thresholds 1,...,10.
    fixed = likelihood_size(left[2][0], right[2][1])
    random = likelihood_size(sum(v[0] for v in left[1:11])/M,
                             sum(v[1] for v in right[1:11])/M)

    # Full fine grid dominates all adaptive programmed shifts.
    ell = beta0*step/r
    assert a*ell >= 1
    w = exp_negative_upper(ell)
    # Round up to 25 decimals before exponentiation for a smaller certificate.
    w = F(ceiling(w*10**25), 10**25)
    y = w*w/(1-step)
    assert y < 1
    fine_p = (1-rho)*step/(1+step)
    fine_chi = rho**2*ell**2*y**a/(fine_p*(1-y))
    for k in range(a):
        b1, b2 = bin_bracket(left, k), bin_bracket(right, k)
        assert b2[0] > 0
        fine_chi += max_difference(b1, b2)**2/b2[0]
    fine_min = ceiling(2*F(4, 5)**2/fine_chi)

    # Known random offsets dominate any side encoding. Count zero is assessed
    # threshold by threshold, then use a geometric bound over the remainder.
    e2 = rho**2*w**(2*a+2)/(1-w*w)
    full_chi = e2*(1+delta)/((1-rho)*(a+1)*step)
    for j in range(1, a+1):
        e = max_difference(left[j], right[j])**2
        full_chi += e/right[j][0]
        e2 += e
    x = 1-delta
    p = (1-rho)*delta/(1+delta)
    z = F(1, 10**41)
    assert exp_negative_upper(beta0*delta/r) < z
    # Cell one differs by at most its zero-cell difference plus rho*z.
    # For the remaining cells use the unnormalized geometric fast tail.
    full_chi = (full_chi/M+(2*e2/M+2*rho**2*z**2)/(p*x)
                +rho**2*(1+z)**2*z**2/(p*x*(x-z*z)))
    full_min = ceiling(2*F(4, 5)**2/full_chi)
    print("CDF enclosures by uniformization and Poisson series")
    print("Grid thresholds", a, "Poisson truncation", 112)
    print("Adaptive programmed, necessary", fine_min)
    print("Programmed threshold 2, sufficient", fixed)
    print("All random-shift labels, necessary", full_min)
    print("One bit flagging thresholds 1 to 10, sufficient", random)
    print("Counts-only necessary / one-bit sufficient exceeds", hidden//random)
    print("One-bit sufficient / all-label necessary below", ceiling(F(random, full_min)))
    print("Programmed sufficient / fine-bin necessary below", ceiling(F(fixed, fine_min)))
    assert fine_min < fixed < full_min < random < hidden
    assert (fine_min, fixed, full_min, random) == (
        1135285, 22886042, 385371057, 9251759101)
    assert hidden > 139*random and random < 25*full_min and fixed < 21*fine_min


def main():
    r, delta, a = F(1, 10**4), F(1, 20), F(1, 2)
    M = 2048
    step = delta/M
    rho = r*a
    beta0 = F(19, 100)
    rows = []
    for tau in (1, 2):
        eta = r*tau
        h = 1-eta
        q = a*h*h/(tau+a*h)
        mu = 1/(1+rho*h)
        f0 = 1/(mu*(1-q))
        fprime = -(q+eta)/(mu*mu*eta*(1-q)**2)
        moment = mu-(1-rho)
        assert moment == r**2*a*(tau+a*h)/(1+r*a*h)
        t = beta0*tau*mu
        assert t < 1 and (1-t)**2 > q*(1+t)**2
        rows.append((q, f0, fprime, moment))
    q1, b1, fprime1, m1 = rows[0]
    q2, b2, fprime2, m2 = rows[1]
    assert q1/q2 > F(5, 3) and m2 > m1
    upper = b1*step
    separation = upper+fprime1*step**2/2-b2*step
    assert upper >= b2*step > 0 and fprime2 < 0 and separation > 0
    scheduled = ceiling(40*upper/separation**2)
    bit = ceiling(40*upper*M/separation**2)
    assert beta0*delta/r == 95
    z = exp_negative_upper(beta0*delta/r)
    g = (m2-m1)/delta+rho/M+rho*r*z/(beta0*delta)
    p = (1-rho)*delta/(1+delta)
    x = 1-delta
    assert x > z*z
    chi = (2*g*g+(g+rho*z)**2/x+rho**2*(1+z)**2*z**2/(x*(x-z**2)))/p
    necessary = ceiling(2*F(4, 5)**2/chi)
    assert necessary > 6*bit
    assert (necessary, scheduled, bit) == (1290106091321, 97895039, 200489038921)
    print("Tick", delta, "r", r, "grid", M, "step", step)
    print("One programmed shift", delta-step)
    print("Certified lower probability separation", separation)
    print("Target maximum error 1/10")
    print("Programmed shift, sufficient", scheduled)
    print("Uniform shift plus one bit, sufficient", bit)
    print("Uniform shift without label, necessary", necessary)
    print("Integer part of necessary / sufficient (one bit)", necessary//bit)
    print("Integer part of necessary / sufficient (programmed)", necessary//scheduled)
    left = bounds(r, q1, m1+1-rho, step)
    right = bounds(2*r, q2, m2+1-rho, step)
    sharpened(left, right, M, step, delta, rho, beta0, r, necessary)
    print("PASS exact finite-grid comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
