# Missed events in forward-passage data

[Jiangjie Qiu, *What one forward turn can identify*, v3](https://doi.org/10.5281/zenodo.25628940) · [New one-law results](../one-law/README.md) · [Archived v2](https://doi.org/10.5281/zenodo.25627917) · [PDF](../Forward-Turns.pdf) · [LaTeX](../Forward-Turns.tex) · [v1](https://doi.org/10.5281/zenodo.25315063)

Pages 6–13 extend the earlier [stationary-turn calculation](../Stationary-Turns.pdf). The original [joint paper](https://doi.org/10.5281/zenodo.25242186) and its authorship are unchanged. This independent preprint awaits mathematical review. OpenAI Codex assisted with the arguments, verification programs and writing.

## What the observations determine

* Each true event is a new integer record of the net count. Each event is retained independently with probability $\eta>0$. Starting at a stationary retained event, the two exact time laws to the first and second subsequent retained events identify $\eta$ on a finite single-affinity network with unit count steps. This uses analytic continuation. The calculation does not give a stable estimator for empirical transforms.
* A known positive multiple $m$ of the count period makes the first $\max(2,m)$ total-time distributions sufficient for affinity as well. A period bound $q\ge2$ gives the sufficient length $2q-2$.
* On a deterministic cycle of independent durations with one exceptional short-time phase, the exact joint law of three observed gaps identifies both cycle length and retention. For the two examples on page 1 the lag-two covariance at Laplace parameter $7/4$ has opposite signs for all positive retention probabilities. This last test uses the stated time units.

## Reproduce the checks

Use Python 3.12 and the [repository requirements](../../requirements.txt). In this directory run the following commands in a disposable copy if you want to keep the reference tables unchanged.

```sh
python -m pip install -r ../../requirements.txt
python -B check_period.py
python -B check_short_gaps.py
```

[check_period.py](check_period.py) continues the matrix polynomial around two circles on twelve networks. It checks the return law and the affinity identity in [period-checks.csv](period-checks.csv). The large-parameter calculation in [eta-wide.csv](eta-wide.csv) uses the returning spectral subspace directly. It estimates full retention from a positive returning first transform, and otherwise uses the ratio in Theorem 1. The finite grid is illustrative. The proof only asserts the sign for sufficiently large arguments.

[check_short_gaps.py](check_short_gaps.py) checks the covariance polynomial by symbolic division, tests 108 short-time profiles and regenerates [short-exact.csv](short-exact.csv) by matrix evaluation. The tables contain floating-point results. Last digits can depend on the linear algebra library. The analytic proofs are in the paper. These additions have no Lean certificate.

To typeset the paper, run `pdflatex -no-shell-escape Forward-Turns.tex` twice from the parent directory. The source is self-contained. The CC BY 4.0 terms of the Zenodo note apply to the PDF.
