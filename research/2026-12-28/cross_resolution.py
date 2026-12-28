"""Numerical diagnostics for the two supplements. Run with Python 3.9+.

Requires NumPy and mpmath. Use the two verify_*.py files for exact arithmetic.
All CSVs are written in the current directory. No network calls are used.
"""
import csv
import os
for thread_variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[thread_variable] = "1"

from mpmath import mp
import numpy as np


def save_csv(name, headers, rows):
    with open(name, "w", encoding="ascii", newline="") as destination:
        writer = csv.writer(destination, lineterminator="\n")
        writer.writerow(headers)
        writer.writerows(rows)


def true_transform(s, eta, mu, q, sqrt_function):
    up = 1/(mu*eta*(1-q))
    down = q*up
    on = up+down+s
    first = 2*up/(on+sqrt_function(on*on-4*up*down))
    return eta*first/(1-(1-eta)*first)


class Law:
    """Spectral density quadrature. The fast measure uses exponential masses."""

    def __init__(self, r, a, tau, known_mean, nodes):
        eta = r*tau
        h, self.rho = 1-eta, r*a
        lam = 1/(1+r*a*h)
        self.kappa = lam if known_mean else 1.0
        self.mean = lam/self.kappa
        q = a*h*h/(tau+a*h)
        w = np.arange(1, nodes)*np.pi/nodes
        c = 2*np.sqrt(q)*np.cos(w)
        omeg = (1+q-c)/(tau*self.mean*(1-q))
        self.edge = (1-np.sqrt(q))/(1+np.sqrt(q))/(tau*self.mean)
        self.rates = omeg/r
        heights = (2*q/(self.mean*(1-q)*nodes))*np.sin(w)**2/(h*h+q-h*c)
        self.p = heights/self.rates
        assert abs(sum(self.p)/self.rho-1) < 2e-13
        fast_m1 = r*r*a*(tau+a*h)/(self.kappa*(1+r*a*h))
        assert abs(sum(self.p/self.rates)/fast_m1-1) < 2e-13
        assert abs((1-self.rho)/self.kappa+fast_m1-self.mean) < 2e-15
        for node in (0.1, 1.0, 7.0, 1/r, 4/r):
            observed = (1-self.rho)*self.kappa/(self.kappa+node)
            observed += np.sum(self.p*self.rates/(self.rates+node))
            expected = true_transform(node, eta, self.mean, q, np.sqrt)
            assert abs(observed/expected-1) < 3e-11

    def components(self):
        return np.r_[1-self.rho, self.p], np.r_[self.kappa, self.rates]

    def fast_tail(self, delta, count):
        # Set mass at zero exactly to avoid losing a tiny matched signal.
        times = np.arange(1, count+1)*delta
        return np.r_[self.rho, self.p @ np.exp(-np.outer(self.rates, times))]

    def uniform_below(self, delta, cut):
        p, z = self.components()

        def integral(t):
            return p @ (t+np.expm1(-z*t)/z)

        return (integral(cut)-integral(max(0., cut-delta)))/delta

    def clock_marginal(self, delta):
        p, z = self.components()
        x = z*delta
        miss = -np.expm1(-x)
        zero = p @ (1-miss/x)
        one = p @ (miss*miss/x)
        return np.array([zero, one, 1-zero-one])


def h2(x, y):
    return np.sum(((x-y)/(np.sqrt(x)+np.sqrt(y)))**2)


def reset_bins_h2(law, rival, delta, count):
    assert law.rho == rival.rho
    slow = 1-law.rho
    x, y = law.kappa*delta, rival.kappa*delta
    ax, ay = -np.expm1(-x), -np.expm1(-y)
    j = np.arange(count)
    px, py = slow*ax*np.exp(-x*j), slow*ay*np.exp(-y*j)
    # Keep differences of matched masses out of nearly equal floating totals.
    left, right = law.fast_tail(delta, count), rival.fast_tail(delta, count)
    px0, py0 = px-np.diff(left), py-np.diff(right)
    dp = (px-py)-np.diff(left-right)
    head = np.sum((dp/(np.sqrt(px0)+np.sqrt(py0)))**2)
    # Beyond count, add the exact contribution of the slow geometric tails.
    # The fast remainder is checked by doubling count and the quadrature order.
    c = -np.expm1(-(x+y)/2)
    e = np.exp(-y/2)*np.expm1((y-x)/2)
    geom = 2*e**2/(c*(c+np.sqrt(ax*ay)))
    tail_diff = np.exp(-count*y/2)*np.expm1(count*(y-x)/2)
    tail = slow*(tail_diff**2+np.exp(-(x+y)*count/2)*geom)
    return head+tail


def resolution_row(known_mean, r, b, nodes, count):
    laws = [Law(r, 0.5, tau, known_mean, nodes) for tau in (1, 2)]
    delta = r*b
    bins = reset_bins_h2(*laws, delta, count)
    clock = h2(*(law.clock_marginal(delta) for law in laws))
    probabilities = np.array([law.uniform_below(delta, r/2) for law in laws])
    offsets = h2(*(np.array([p, 1-p]) for p in probabilities))
    beta = laws[1].edge
    reference = r*b**(-4)*np.exp(-2*b*beta) + (r**4 if known_mean else 0)
    return np.array([delta, beta, bins, clock, offsets, bins/reference,
                     clock/(r/(1+b)**3), offsets/(r/(1+b))])


def resolution_table():
    rows, max_err = [], 0
    r = 1e-4
    for known_mean in (False, True):
        print("Latent mean", "one" if known_mean else "free", "r =", r)
        print("     b         reset H^2        clock H^2      offsets H^2")
        for b in (0.25, 1, 4, 8, 16, 32, 64, 128, 256, 500):
            k = max(4, int(np.ceil(300/b)))
            first = resolution_row(known_mean, r, b, 192, k)
            second = resolution_row(known_mean, r, b, 384, 2*k)
            error = float(np.max(np.abs(first/second-1)))
            max_err = max(max_err, error)
            assert error < 1e-6
            print(f"{b:6g}", *(f"{v:16.6e}" for v in second[2:5]))
            rows.append(["one" if known_mean else "free", r, b]
                        + [f"{v:.9g}" for v in second])
    save_csv("resolution.csv", ["latent_mean", "r", "b", "delta", "beta_second",
             "H2_reset", "H2_clock_0_1_rest", "H2_offset_early",
             "reset_over_large_b_proxy", "clock_over_rate", "offset_over_rate"], rows)
    print("Quadrature and truncation relative change below 1e-6.")

def critical_contrast(gamma, k, digits):
    """Squared mean separation divided by the sum of one-gap variances."""
    with mp.workdps(digits):
        delta, b = mp.mpf(1)/20, 2**k
        r = delta/b
        order = (gamma+1)//2
        times = [delta/(2**i) for i in range(1, k-2)]

        def observation(pair, grid):
            tau = 1 if order == 1 else pair+1
            eta = r*tau
            a, h = mp.mpf(1)/2, 1-eta
            if order == 1:
                q, mu = mp.mpf(pair+1)/4, mp.mpf(1)
            else:
                q, mu = a*h*h/(tau+a*h), 1/(1+r*a*h)

            def laplace(s):
                return true_transform(s, eta, mu, q, mp.sqrt)

            terms = [t**(order-1)*laplace(1/t) for t in grid]
            second = mp.fsum((t*u)**(order-1)*laplace(1/t+1/u)
                             * ((1+delta/t)*(1+delta/u)/(1+delta/t+delta/u))**gamma
                             for t in grid for u in grid)
            first = mp.fsum(terms)
            return first, second-first**2

        def signal(grid):
            (left, variance1), (right, variance2) = [observation(pair, grid)
                                                    for pair in (0, 1)]
            return (left-right)**2/(variance1+variance2)

        reference = signal([delta])
        pooled = signal(times)
        return (len(times), reference, pooled, pooled/reference,
                pooled/reference/len(times))


def critical_table():
    rows = []
    print("Gamma shape | b | scales | pooled signal ratio over one scale")
    for gamma in (1, 3):
        for k in (6, 10, 14, 18, 22, 26, 30):
            low = critical_contrast(gamma, k, 58)
            high = critical_contrast(gamma, k, 80)
            with mp.workdps(80):
                assert all(abs(x/y-1) < mp.mpf('1e-25') for x, y in zip(low, high))
            print(f"{gamma} {2**k:10d} {high[0]:3d} {mp.nstr(high[3], 7):>12}")
            rows.append([gamma, 2**k, high[0]]+[mp.nstr(x, 11) for x in high[1:]])
    save_csv("critical.csv", ["shape", "b", "scales", "one_scale_signal",
             "pooled_signal", "gain", "gain_per_scale"], rows)
    print("58 and 80 decimal digits agree within 1e-25 relative error.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    resolution_table()

    critical_table()
    print("PASS numerical consistency checks. These calculations are not certificates.")
