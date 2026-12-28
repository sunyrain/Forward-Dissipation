"""Exact rational certificates. Python 3.9+ standard library, no files required."""
from fractions import Fraction as F
from math import ceil


def exp_minus_bounds(x, n=80):
    """A lower and upper rational endpoint for exp(-x), x >= 0."""
    assert x >= 0 and n+2 > x
    term = F(1)
    value = term
    for k in range(1, n+1):
        term = term*x/k
        value += term
    next_term = term*x/(n+1)
    upper = value+next_term/(1-x/(n+2))
    return 1/upper, 1/value


def decimal(x, digits=12, upward=False):
    scale = 10**digits
    k = ceil(x*scale) if upward else (x*scale)//1
    return f"{k//scale}.{k%scale:0{digits}d}"


def model(r, a, tau, kappa):
    eta = r*tau
    h = 1-eta
    rho = r*a
    lam = 1/(1+rho*h)
    mu = lam/kappa
    q = a*h*h/(tau+a*h)
    f0 = 1/(mu*(1-q))
    fp = -f0*(q+eta)/(mu*eta*(1-q))
    assert 0 < q < h*h and eta < 1
    assert rho == eta*q/(h*(h-q))
    assert lam == (h-q)/(h*(1-q))
    assert (1-rho)*kappa == (1-q/h**2)/(mu*(1-q))
    first_fast = mu - (1-rho)/kappa
    assert first_fast == r*r*a*(tau+a*h)/(kappa*(1+r*a*h))
    return q, mu, f0, fp


def fast_rate_above(q, tau, mu, c):
    # beta > c iff sqrt(q) < (1-c*tau*mu)/(1+c*tau*mu)
    x = c*tau*mu
    assert 0 < x < 1 and q*(1+x)**2 < (1-x)**2


def clock_certificate():
    r, a, delta, kappa = F(1, 10000), F(1, 2), F(1, 20), F(1)
    rho, alpha, c = r*a, F(1, 10), F(19, 100)
    q1, mu1, f01, fp1 = model(r, a, F(1), kappa)
    q2, mu2, f02, fp2 = model(r, a, F(2), kappa)
    fast_rate_above(q1, F(1), mu1, c)
    fast_rate_above(q2, F(2), mu2, c)
    assert q1/q2 > F(5, 3)
    assert mu2-mu1 == r*r*a*mu1*mu2
    assert 0 < mu2-mu1 < F(5, 10**9)
    _, tail = exp_minus_bounds(c*delta/r, 300)
    assert tail < F(553, 10**44)
    # Both slow densities are (1-rho)*exp(-y). In reset bin zero the
    # absolute probability difference is at most rho*tail. In bin j>=1
    # it is at most rho*tail**j. Denominators dominate slow masses.
    pbase = (1-rho)*delta/(1+delta)
    z = tail**2/(1-delta)
    chi = rho*rho/pbase*(tail**2+z/(1-z))
    necessary = ceil(2*(1-2*alpha)**2/chi)
    assert chi < F(34, 10**91)
    assert necessary > 389*10**87
    # Uniform hidden phase, all ties retained. Use a threshold halfway
    # between the two tie probabilities. Their separation is at least gap.
    gap = (mu2-mu1-rho*r*tail/c)/delta
    assert gap > F(999, 10**10)
    phase_refresh = (1-rho)*(1-2*delta)
    tie_upper = rho+delta/2
    sufficient = ceil(4*tie_upper*(1+2/phase_refresh)/(alpha*gap**2))
    assert sufficient < 33*10**13
    # Independent offsets retained. Subtractive dithering gives additive
    # Unif[0,delta]. For Y+noise < t integrate (t-y)*f(y)/delta on [0,t].
    t = r*F(1, 2)
    assert 0 < t < delta
    noise_hi = f01*t*t/(2*delta)
    noise_lo = noise_hi+fp1*t**3/(6*delta)
    other_hi = f02*t*t/(2*delta)
    assert 0 < other_hi < noise_lo < noise_hi
    # The midpoint of the two separate bounds is an implementable cutoff.
    dither = ceil(4*noise_hi/(alpha*(noise_lo-other_hi)**2))
    assert dither < 16*10**10
    assert necessary > 10**75*sufficient
    print("Same pair, same tick, maximum error <= 1/10")
    print("q1, q2", q1, q2)
    print("mu1, mu2", mu1, mu2)
    print("mean difference in [", decimal(mu2-mu1, 18), ",",
          decimal(mu2-mu1, 18, True), "]")
    print("reset bins : necessary >=", necessary)
    print("shared clock, ties only : sufficient <=", sufficient)
    print("retained independent offsets : sufficient <=", dither)
    print("shared tie separation >=", decimal(gap, 16))
    print("dither probability threshold", (noise_lo+other_hi)/2)
    print("PASS finite clock and dither bounds")


def cdf_bounds(q, eta, t):
    h = 1-eta
    rate = (h-q)/(h*(1-q))
    rho = eta*q/(h*(h-q))
    fast_rate_above(q, F(1), F(1), F(1, 6))
    slow_l, slow_h = exp_minus_bounds(t*rate)
    # On t>=1/2 and eta<=1/1000, beta*t/eta >= 250/3.
    assert t >= F(1, 2) and eta <= F(1, 1000)
    _, tail = exp_minus_bounds(F(250, 3), 250)
    return 1-(1-rho)*slow_h-rho*tail, 1-(1-rho)*slow_l


def blind_threshold():
    eta, alpha = F(1, 1000), F(1, 10)

    def diff(t):
        p, u = cdf_bounds(F(1, 2), eta, t)
        l, q = cdf_bounds(F(1, 4), eta, t)
        return p-q, u-l

    low, high = F(1), F(101, 100)
    assert diff(low)[0] > 0 and diff(high)[1] < 0
    for _ in range(55):
        mid = (low+high)/2
        x, y = diff(mid)
        assert x*y > 0
        if x > 0:
            low = mid
        else:
            high = mid
    assert diff(low)[0] > 0 > diff(high)[1]
    lo, hi = diff(F(1))
    p_lo, p_hi = cdf_bounds(F(1, 4), eta, F(1))
    chi = hi*hi/(p_lo*(1-p_hi))
    necessary = ceil(2*(1-2*alpha)**2/chi)
    sufficient = ceil(1/(alpha*lo**2))
    assert necessary > 5*10**11
    d2lo, d2hi = diff(F(2))
    assert d2hi < 0
    sufficient_two = ceil(1/(alpha*d2hi**2))
    print("Known eta=1/1000, q=1/4 versus q=1/2, latent means one")
    print("opposite signs at endpoints enclosing a blind cutoff in [",
          decimal(low, 16), ",", decimal(high, 16, True), "]")
    print("CDF difference at 1 in [", decimal(lo, 17), ",",
          decimal(hi, 17, True), "]")
    print("mean cutoff : necessary >=", necessary, "sufficient <=", sufficient)
    print("cutoff at two : sufficient <=", sufficient_two)
    print("PASS exact CDF enclosures and testing inequalities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    clock_certificate()
    blind_threshold()
