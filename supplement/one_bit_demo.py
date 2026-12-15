"""Finite-sample risk in a known homogeneous three-site family.

Use python -B one_bit_demo.py --csv
Requires numpy and scipy. This deterministic calculation integrates binomial
laws, without random simulation. It uses the exact inverse of the known model.
It does not implement the compact projection over general networks.
"""
import argparse
import csv
from functools import lru_cache
from math import ceil, log, log2, expm1, asinh, sinh, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import binom


def tick(A, t):
    # cosh(alpha)-1 = 2*sinh(alpha/2)^2. Use this for small frequencies.
    alpha = A/6
    f = 3*(2*asinh(sqrt(sinh(alpha/2)**2+t*t/8))-alpha)
    return -expm1(-f)


def inverse(p,t):
    # Solve cosh(A/6+f/3)-cosh(A/6) = t^2/4 for A.
    f = -np.log1p(-np.asarray(p))
    return 6*np.arcsinh(t*t/(8*np.sinh(f/6)))-f


@lru_cache(maxsize=512)
def risk_at_rate(A,t,n):
    # Estimate in [0,upper], with the same cap for all three designs.
    # Tick probability decreases with A. Pool both constant-loss tails.
    upper = min(1.,40*t)
    prob = tick(A,t)
    lo = int(np.floor(n*tick(upper,t)))
    hi = int(np.ceil(n*tick(0.,t)))
    r = (upper-A)**2*binom.cdf(lo,n,prob) + A**2*binom.sf(hi-1,n,prob)
    for i in range(lo+1,hi,16384):
        counts = np.arange(i,min(i+16384,hi))
        estimates = np.clip(inverse(counts/n,t),0.,upper)
        r += np.sum(binom.pmf(counts,n,prob)*(estimates-A)**2)
    assert 0 <= r <= 1+1e-9
    return float(r)


def evaluate(ell,A):
    # The constants below are illustrative choices for this known family.
    # Calibration is unnecessary because all nuisance parameters are known.
    H = int(log2(ell/48))
    grid = [2.**(-i) for i in range(3,H+1)]
    pilot = [ceil(8*(1+log(t/grid[-1]))/t) for t in grid[:-1]]
    left = ell-sum(pilot)
    assert left//len(grid)>0
    weights = []
    survival = 1.
    for t,n in zip(grid,pilot):
        # A pilot marks this rate if the empirical tick fraction is < 0.9*t.
        # Use the exact rational threshold 9/(10 * 2^j) for the cutoff.
        cutoff = (9*n-1)//(10*round(1/t))
        hit = binom.cdf(cutoff,n,tick(A,t))
        weights.append(survival*hit)
        survival *= 1-hit
    weights.append(survival)
    assert abs(sum(weights)-1)<1e-12
    two = sum(w*risk_at_rate(A,t,left) for w,t in zip(weights,grid))
    # In this nonadaptive one-bit design the final batches are assigned
    # in advance. Its decoder uses the batch selected by the same pilot.
    split = sum(w*risk_at_rate(A,t,left//len(grid)+(i<left%len(grid)))
                for i,(w,t) in enumerate(zip(weights,grid)))
    unit = risk_at_rate(A,1.,ell)
    norm = (ell*A+1)/(ell*ell)
    return [ell,A,sum(pilot),len(grid),sum(t*w for t,w in zip(grid,weights)),
            two,split,unit,two/norm,split/norm,unit/norm]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser=argparse.ArgumentParser()
    parser.add_argument("--csv",action="store_true")
    args=parser.parse_args()
    assert tick(0.,1.)==0.875
    for t in (1.,0.25,0.01,1./4096):
        for A in (0.,t,1.):
            assert abs(inverse(tick(A,t),t)-A)<1e-7
    rows=[evaluate(ell,A) for ell in (1024,4096,16384,65536)
          for A in (0.,1/ell,1/sqrt(ell),0.1,0.5,1.)]
    cols=["turns","affinity","pilot_turns","levels","mean_selected_sqrt_rate",
          "mse_two_batch","mse_fixed_split","mse_unit","ratio_two_batch",
          "ratio_fixed_split","ratio_unit"]
    print("Risk divided by A/ell+ell^-2 in a known one-parameter model")
    print("turns affinity  two_batch  fixed_split  unit_rate")
    for row in rows:
        print(f"{row[0]:5d} {row[1]:8.6f} {row[-3]:10.3f} {row[-2]:12.3f} {row[-1]:10.3f}")
    if args.csv:
        with Path(__file__).with_name("one_bit_risk.csv").open("w",encoding="utf-8",newline="") as f:
            w=csv.writer(f)
            w.writerow(cols)
            w.writerows(rows)


if __name__=="__main__":
    main()
