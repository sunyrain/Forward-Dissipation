# One observed waiting-time law

[Jiangjie Qiu, *What one forward turn can identify*, v3](https://doi.org/10.5281/zenodo.25628940) · [PDF](../Forward-Turns.pdf) · [LaTeX](../Forward-Turns.tex) · [Earlier two-law results](../retention/README.md) · [中文审读](../Review.zh-CN.md)

The observation is the time from a stationary retained passage to the next retained passage. Each new integer record is retained independently with probability $\eta>0$. Hidden states continue through misses. The counting process has unit count steps and a single positive affinity $A$. See page 6 for the rate ratios, channel reversals and start convention.

## What has changed

The earlier result identified retention from two total-time laws on a general finite network. Pages 14–18 now give a one-law argument for both retention and affinity among all candidates with at most **two physical states**. This bound includes transient landing states. It does not require advance knowledge of the count period, rank or channel pattern. The entropy production rate in units of Boltzmann's constant is then $A/(\eta\,\mathbb E Y)$.

Pages 27–29 give two other sufficient settings without a state-count bound. The first requires $D=U/e^A$. The second uses invertibility, period one, irreducibility of the folded determinant and a simple folded spectrum at the real edge. Each result compares candidates **within** its stated family. The periodic example on page 1 precludes an unrestricted affinity claim.

## Exact observation counts in at most two states

A repeated positive node requests consecutive derivatives starting with the value. At zero the value is free and derivatives start with order one. The first $m$ moments therefore cost $m$ entries.

| Input | Guarantee | Pages |
|---|---|---|
| Any six fixed entries | Some positive models agree on the list and differ in both targets | 23 |
| Any fixed seven | Generic local identification | 23 |
| First eight nodes below | Global identification for generic positive true models against all allowed rivals | 24 |
| All 15 nodes below | Global identification for every model | 22, 24 |
| First 31 moments | Global certificate when the constrained matrix has rank 34 | 25 |
| Any 44 entries | Global identification for every model | 19–21 |

Use $s_j=\exp(\sqrt{p_j}/10)$ for the first 15 primes $p_j$, beginning with 2. The exact formulas matter. Page 30 compares this design with $2^{j-6}s_j$ in one time unit. Rounding or sampling introduces separate error questions. No optimality claim is made for the sufficient counts.

## Run the checks

Tested with Python 3.12.10, SymPy 1.14.0 and mpmath 1.3.0. Run from this directory with assertions enabled. The scripts use no network services.

~~~sh
python -m pip install sympy==1.14.0 mpmath==1.3.0
python -B recover.py
python -B models.py
python -B jacobian.py
python -B check.py
python -B sensitivity.py
~~~

* [recover.py](recover.py) reads **only orders 0–31** of the two scalar series. No rates or state vectors enter. It constructs a 34 by 35 matrix and uses the quartic pairing and derivatives at zero in the two worked examples. This program implements the worked inversion for these examples. A general solver for all degeneracies would also need the branch cases on pages 15–18.
* [models.py](models.py) separately generates Taylor coefficients $(-1)^n\mathbb E[Y^n]/n!$ for $0\le n\le48$ by the matrix quadratic. By default it compares them to [aligned.txt](aligned.txt) and [directed.txt](directed.txt) without modifying either file. The optional flag --write replaces those synthetic fixtures.
* [jacobian.py](jacobian.py) differentiates the matrix and invariant-row equations over the rationals. The three determinants on page 23 have residues 1, 32 and 42 modulo 101.
* [check.py](check.py) checks the held-out orders 32–48 in the recovered equation. Elimination from the rate matrices produces the same primitive polynomial up to a scalar in each example. It also checks the pole-count witness, branch limits, a shared endpoint, a singular symmetric example, a return pole and 3,140 alternating rate quadruples.
* [sensitivity.py](sensitivity.py) uses 72 and 108 decimal digits to compare two 15-node designs at the directed example. The log-coordinate Jacobian condition numbers are approximately $6.18\times10^{12}$ and $8.03\times10^7$. Neither value is a statistical error bound.

| Scalar input | Mean gap | Recovered retention | Recovered $e^A$ |
|---|---:|---:|---:|
| aligned.txt | 20/21 | 2/5 | 4 |
| directed.txt | 85/243 | 1/2 | 4 |

Run pdflatex twice on Forward-Turns.tex from the parent directory with shell escape disabled. The PDF is distributed under CC BY 4.0. This single-author research note awaits independent mathematical review. OpenAI Codex assisted with arguments, checks and writing. The scripts test examples and algebraic calculations. They do not constitute a formal verification of the proofs.
