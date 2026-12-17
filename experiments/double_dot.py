"""Synthetic net turns, conditional on the published three-state DQD rates.
Utsumi et al. https://arxiv.org/pdf/0908.0229#page=3, Eq. 10 and rates below it.
"""
import sys
from pathlib import Path
import csv
from concurrent.futures import ThreadPoolExecutor
from math import log, atanh
import numpy as np
from numba import njit

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"calculations"))
import sampling as estimator

# States L, R, D. Numbers in kHz, times in ms. Gamma_ij goes from j to i.
PLUS = np.array([1.8, 4., 1.5])
MINUS = np.array([1., 1.7, .3])
SIZES = np.array([1000, 10000, 100000])
STREAMS = 128
R = .5  # fixed in advance, in inverse milliseconds
SEED = 911300


def theory():
    p, q = PLUS.prod(), MINUS.prod()
    s = PLUS+MINUS
    k1 = s@np.roll(s,-1) - PLUS@np.roll(MINUS,-1)
    mu = k1/(p-q)
    var = ((p+q)*mu**2 - 2*s.sum())/(p-q)
    return dict(affinity=log(p/q), mean_ms=mu, variance_ms2=var, moment_floor=2*mu**2/var,
                three_site_floor=6*atanh(mu**2/(3*var)))


@njit(nogil=True)
def draw(n, seed):
    np.random.seed(seed)
    t = np.zeros(n)
    for i in range(n):
        d = 0
        while d < 3:
            j = d%3
            rate = PLUS[j]+MINUS[j]
            t[i] += np.random.exponential()/rate
            d += 1 if np.random.rand()*rate < PLUS[j] else -1
    return t


def stream(i):
    t = draw(SIZES[-1], SEED+i)
    rng = np.random.default_rng(SEED+STREAMS+i)
    y = R*t
    counts = rng.poisson(y)
    def avg(a):
        return np.cumsum(np.add.reduceat(a, np.r_[0, SIZES[:-1]]))/SIZES
    obs = np.stack([avg(counts == j) for j in range(estimator.D)], -1)
    g = [np.exp(-y)]
    for j in range(1, estimator.D):
        g.append(g[-1]*y/j)
    means = np.stack([avg(a) for a in g], -1)
    logs = np.stack([avg(np.log(s+g[0]-g[1]+3*g[2])) for s in estimator.SHIFTS], -1)
    return np.c_[obs, means, logs], np.array([(t[:n].mean(), t[:n].var(ddof=1)) for n in SIZES])


def write(name, rows):
    with (HERE/name).open("w", newline="") as fp:
        w = csv.DictWriter(fp, fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)


def main():
    truth = theory()
    print(truth)
    write("reference.csv", [truth])
    draw(1, SEED)
    with ThreadPoolExecutor(6) as pool:
        sims, moments = zip(*pool.map(stream, range(STREAMS)))
    estimator.GRID = SIZES
    values, rejected, _ = estimator.analyze(np.array(sims))
    moments = np.array(moments)
    rows, summary = [], []
    for h,n in enumerate(SIZES):
        for i in range(STREAMS):
            row = dict(stream=i, seed=SEED+i, cycles=n, mean_ms=moments[i,h,0],
                       variance_ms2=moments[i,h,1])
            for k, label in enumerate(estimator.NAMES):
                row[label] = values[i,h,k]
                row[label+"_reject"] = int(rejected[i,h,k])
            rows.append(row)
        for k, label in enumerate(estimator.NAMES):
            v = values[:,h,k]
            bad = rejected[:,h,k]
            q = np.quantile(v[~bad], [.05, .5, .95]) if not bad.all() else [None]*3
            summary.append(dict(cycles=n, method=label, streams=STREAMS, mean_ms=moments[:,h,0].mean(),
                                variance_ms2=moments[:,h,1].mean(), p05=q[0], median=q[1], p95=q[2],
                                overshoots=int(((v>truth["affinity"]) & ~bad).sum()),
                                rejected=int(bad.sum())))
        print(summary[-1])
    write("streams.csv", rows)
    write("bounds.csv", summary)
    assert abs(moments[:,-1,0].mean()-truth["mean_ms"]) < .01
    assert abs(moments[:,-1,1].mean()-truth["variance_ms2"]) < .06


if __name__ == "__main__":
    main()
