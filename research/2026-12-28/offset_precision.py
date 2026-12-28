"""Numerical comparisons for Clock-Offsets.tex. Requires NumPy.

Compare squared Hellinger distances of reported symbols. The positive count
tail is put in one final cell. Refinement checks below are numerical only.
"""
import csv
import os
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


def fast_survival(r, a, tau, nodes, times):
    h = 1-r*tau
    q = a*h*h/(tau+a*h)
    mu = 1/(1+r*a*h)
    angles = np.arange(1, nodes)*np.pi/nodes
    c = 2*np.sqrt(q)*np.cos(angles)
    omega = (1+q-c)/(tau*mu*(1-q))
    heights = (2*q*np.sin(angles)**2
               / (mu*(1-q)*nodes*(h*h+q-h*c)))
    weights = r*heights/omega
    assert abs(weights.sum()/(r*a)-1) < 2e-13
    assert abs((r*weights/omega).sum()*((1+r*a*h)/(r*r*a*(tau+a*h)))-1) < 2e-13
    result = []
    for start in range(0, len(times), 256):
        chunk = times[start:start+256]
        result.append(weights @ np.exp(-np.outer(omega/r, chunk)))
    return np.concatenate(result)


def observed_counts(r, delta, M, levels, nodes, known):
    # Physical alternatives share kappa=1. In the unknown-retention experiment
    # their fast masses agree as well. Never subtract nearly equal total CDFs.
    a1, tau1 = .5, 1.
    a2, tau2 = (1., 1.) if known else (.5, 2.)
    rho1, rho2 = r*a1, r*a2
    times = (delta/M)*np.arange(1, M*levels+1)
    first = fast_survival(r, a1, tau1, nodes, times).reshape((levels, M))
    second = fast_survival(r, a2, tau2, nodes, times).reshape((levels, M))
    slow_survival = np.exp(-times).reshape((levels, M))
    slow_head = -np.expm1(-times[:M])
    slow_body = slow_survival[:-1]*(-np.expm1(-delta))
    slow = np.vstack((slow_head, slow_body, slow_survival[-1]))

    def fast_cells(mass, survival):
        return np.vstack((mass-survival[0], -np.diff(survival, axis=0), survival[-1]))

    p = (1-rho1)*slow+fast_cells(rho1, first)
    q = (1-rho2)*slow+fast_cells(rho2, second)
    dp = (rho2-rho1)*slow+fast_cells(rho1-rho2, first-second)
    assert max(np.max(abs(p.sum(axis=0)-1)), np.max(abs(q.sum(axis=0)-1))) < 1e-14
    assert np.max(abs(p-q-dp)) < 1e-14
    assert np.min(p) > 0 and np.min(q) > 0
    return np.stack((p, q, dp))


def contributions(v):
    return (v[2]/(np.sqrt(v[0])+np.sqrt(v[1])))**2


def labelled_distance(symbols, start_index, alphabet):
    M = symbols.shape[-1]
    remaining = np.ones(M, dtype=bool)
    total = 0
    first = start_index
    for j in range(alphabet-1):
        if 2*first > M+1:
            break
        group = slice(first-1, 2*first-1)
        total += contributions(symbols[:, 0, group].sum(axis=1))
        remaining[group] = False
        first *= 2
    if remaining.any():
        total += contributions(symbols[:, 0, remaining].sum(axis=1))
    # Positive reports carry no labels.
    total += contributions(symbols[:, 1:].sum(axis=2)).sum()
    return total/M


def design_row(r, delta, M, levels, nodes, known):
    b, c = delta/r, delta/(M*r)
    # V=1 is a diagnostic choice. The uniform theorem permits sufficiently
    # large fixed constants, depending on the model box.
    start_index = max(1, int(np.ceil(1/c)))
    ordinary = observed_counts(r, delta, M, levels, nodes, known)
    fine = observed_counts(r, delta/M, 1, levels*M, nodes, known)
    # Evaluate only the two programmed short binary tests, even if one
    # threshold falls in a later tick. These are not a full fitting procedure.
    tests = []
    for m in (start_index, 2*start_index):
        assert 0 < m <= M*levels
        grouped = np.stack((fine[:, :m, 0].sum(axis=1),
                            fine[:, m:, 0].sum(axis=1)), axis=-1)
        tests.append(contributions(grouped).sum())
    program = sum(tests)/2
    labels = [labelled_distance(ordinary, start_index, H) for H in (1, 2, 4, 8)]
    full = contributions(ordinary).sum()/M
    fine_all = contributions(fine).sum()
    ordered = np.array(labels+[full, fine_all])
    assert np.all(ordered[:-1] <= ordered[1:]*(1+1e-9))
    assert program <= fine_all*(1+1e-9)
    return np.array(labels+[full, program, fine_all, labels[1]/full,
                            full/fine_all, labels[1]/labels[0], labels[3]/labels[0]])

def main():
    r, delta = 1e-4, .05
    # Independent numerical check of the first 48 zero-cell probabilities
    # using the spectral density instead of uniformized jump probabilities.
    from fractions import Fraction as F
    from offset_certificate import bounds
    series = observed_counts(r, delta, 2048, 2, 384, False)
    for position, tau in enumerate((1, 2)):
        h = 1-F(tau, 10000)
        q = h*h/(2*tau+h)
        mu = 1/(1+h/20000)
        enclosures = bounds(1-h, q, mu, F(1, 40960))
        for j, (lo, hi) in enumerate(enclosures[1:]):
            assert abs(series[position, 0, j]-float((lo+hi)/2)) < 5e-16
    print("Spectral and jump-count probabilities agree to 5e-16 absolute error.")
    rows = []
    for known in (False, True):
        record = "known" if known else "unknown"
        print("Retention", record, "r", r, "tick", delta)
        print("   M      c       H=1           H=2        all labels       fine grid")
        for M in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
            values = design_row(r, delta, M, 4, 384, known)
            rough = design_row(r, delta, M, 2, 192, known)
            assert np.max(abs(rough/values-1)) < 3e-7
            c = delta/(M*r)
            rows.append([record, r, delta, M, c]+[f"{x:.9g}" for x in values])
            print(f"{M:4d} {c:7.3f}", *(f"{values[j]:13.6e}" for j in (0, 1, 4, 6)))
    with open("offsets.csv", "w", newline="", encoding="ascii") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["retention", "r", "delta", "M", "c", "H2_counts", "H2_one_bit",
                         "H2_four_labels", "H2_eight_labels", "H2_full", "H2_two_short_tests",
                         "H2_fine_bins", "one_bit_over_full", "full_over_fine",
                         "one_bit_over_counts", "eight_labels_over_counts"])
        writer.writerows(rows)
    print("PASS numerical grid, coarsening and refinement checks.")
    print("Two/four positive-tail cutoff levels and 192/384 spectral divisions agree to 3e-7.")
    print("The comparisons use V=1 for illustration and are not finite error certificates.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
