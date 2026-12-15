# When forward cycle times determine dissipation

Jiangjie Qiu, Yaotian Yang and Honghao Chen

[Main paper](../Forward-Dissipation.pdf) · [Simulation tables](data/README.md) · [Lean proofs](../lean/README.md) · [Repository overview](../README.md)

## Compare two motors

From the repository root, run `python calculations/eight_moments.py`. The script uses the
Python standard library and exact fractions. It constructs the second clock
with [certify.py](certify.py), then expands both one-step quadratics to order
nine and cubes the resulting series. The first eight raw moments agree.
The ninth moment of the higher-cost motor is larger by
$100442349/87960930222080$. The same script checks the double roots at
$t=4$. [Eight.lean](../lean/ForwardDissipation/Eight.lean) proves that both
discriminants stay positive for all real $t<4$.

## Run

From the repository root, run `python source/build.py`. The two supplied
figures are sufficient for typesetting. No external code is executed by TeX.

To check the paper, regenerate the two figures and compare all six CSV
files in a temporary directory, use a fresh Python environment and run

```sh
python -m pip install -r requirements.txt
python verify.py --full
```

This command includes the companion examples. It checks the row and column
counts, labels and numerical entries. The comparison allows a relative
tolerance of `1e-10` or an absolute tolerance of `1e-12` for floating-point
differences between platforms. Run `python checks/reproduce.py` for a quick check of the
manuscript identities and the 32 summaries in Figure 2.

To keep regenerated figures and tables in the working directory, run

```
python checks/reproduce.py
python calculations/reproduce.py
python calculations/data/export_tables.py
python checks/reproduce.py
```

The tested versions are CPython 3.12.10 and the package versions in
`requirements.txt`. The runner uses fixed seeds for the simulated data and writes the
transcript to standard output. Compare with [verification.txt](../checks/verification.txt). The runner
regenerates both figure PDFs. Font rendering and PDF metadata may depend on the host.
The exporter overwrites the four Figure 2 tables. The two calls to
[`checks/reproduce.py`](../checks/reproduce.py) check the archived and regenerated
tables against the individual streams, alongside exact identities from the paper.

## Exact reconstruction with a bound on side states

Run `python calculations/budget.py` for the new computations in Sections 3, 8 to
10 and Appendix A. The four-state example uses exact fractions. It finds
the second root of the degree-two compatibility equation, checks the signs
needed for a positive-rate realization and recomputes both Taylor series.
The logarithms in the printed output are for orientation. No root-finding
with rounded rates enters the certificate. An additional 270 checks exercise
the limiting signs on repeated and mixed lists. The last test uses symbolic
arithmetic over the square root of 13 to verify the nine-state example.
The code illustrates the proof, including an exact distinction at the
seventh moment. It is not a general real quantifier elimination solver.

## Fluctuations and finite-sample checks

Run these from the source root with assertions enabled.

```
python calculations/fluctuations.py
python calculations/count_certificate.py
```

* Section 16. The first program expands the one-step quadratic before
  taking its logarithm. It checks the six-state cumulants in exact fractions
  and brackets the two normalized statistics. It verifies the coefficient
  transform through order 33 and uses 110 decimal digits to illustrate the
  common lower envelope at orders 3 through 12. These finite checks supplement
  the proof. They cannot establish the statement at all orders. The last
  example computes the infimum from eight population probabilities twice.
* Section 18. The second program requires only the Python standard library.
  It bounds both competing laws and the new contrast using rational
  inequalities. It uses the first eight probabilities and one tail event
  to handle all prefix lengths at once. Mode-centered binomial weights are
  rounded down, then the denominator is enlarged by a rigorous error bound.
  An upper bound for p0 and lower bound for p1 make the event of a large
  score less likely by moving probability towards smaller values of V.
  No statistical independence of the histogram bins is assumed. The paired
  improvement is a lower bound at this specified model, rate and sample size.
  It is independent of the Monte Carlo estimates in the figure.

## Work with your own population inputs

From within `calculations/`, the following computes sharp costs,
checks a proposed cost with a known tail rate, and realizes a ring.

```python
from mpmath import mp
from cost import Observations, exponent
mp.dps = 90
data = Observations(cumulants=[mp.mpf(3)/8, mp.mpf(15)/256, mp.mpf(177)/8192])
print(mp.nstr(data.infimum(), 16))
# 6.339246525544491
print([min(mp.eigsy(M,eigvals_only=True)) > 0 for M in data.gram(6*mp.log(3),4)])
# [True, True]
net = data.realize(B=7, N=32)
print(net)  # forward, backward, [(outgoing rate, return rate), ...]
print(mp.nstr(mp.diff(lambda s: exponent(s,32,net),0),30))
# 0.375
```

Use `clocks=[(s1, phi1), (s2, phi2)]` in the constructor for exact Laplace
probabilities, either alone or in combination with cumulants. Supply raw
cumulants in physical time units. Pass decimal strings or high-precision
numbers. Every star in a returned model has the same rates. Increase N if
the trial affinity is strictly above the infimum but a proposed length
fails a positivity test. Theorem 1 guarantees eventual success in exact
arithmetic. The method does not search for the smallest feasible length.

### A single independent Poisson clock

Pass the count probabilities consecutively starting with zero ticks. A group
of length p occupies p slots at the same rate. Do not repeat p0 in clocks.
For the three-state example, a counter of rate 4 gives the following calculation.

```python
from cost import Observations
from mpmath import mp
mp.dps = 130
phi = lambda s: (18/(s+10+mp.sqrt((s+4)*(s+16))))**3
mass = mp.taylor(lambda z: phi(4*(1-z)), mp.zero, 15)
o = Observations(counts=[(4,mass)])
print(mp.nstr(1-o.infimum()/(6*mp.log(3)), 10))
# 3.463334058e-12
print(mp.nstr(o.information(decay=4,ratio='0.25'), 10))
# 16.50749655
```

Separate groups at distinct rates, moments and scalar zero-count clocks
may be combined in one call. The method `information` uses the extra
parameters only to evaluate the analytic rate in Theorem 4. The method
`infimum` never uses them. To repeat a positive rate r, extend its list to
include higher counts. Repetition of an identical zero-count probability
does not add a constraint. Joint counts at different rates are not inputs.

## Sequential inference and class exclusion

Use a fixed independent clock or exact times from independent complete turns.
Select the rate in advance or on independent pilot data. Keep earlier records
to count newly added categories. Do not discard long or zero-count turns.
The examples below run inside `calculations`. No external package is required for these
two routines.

```python
from certify_clock import from_counts, from_times

r = from_counts(10000, [3082, 2923, 1898, 1054])
print(r)  # lower = 5363/5000, not rejected, winning prefix 2
print(from_counts(10**6, [352179, 223682, 182436]))
# reject = True, X upper, prefix 3. The lower value is a sentinel zero.
# Replace the short demonstration sequence by positive resolved times.
print(from_times(["0.33", "0.11", "0.72"], rate="4"))
```

Both examples of histograms use rounded population frequencies. The first
is the three-site model. The second is the two-route illustration in
Section 17. Always include overflow in the denominator. For growing n choose
a deterministic diverging number of bins. The function prefix_length in
confidence.py returns 1 + isqrt(floor(log2 n)). The time procedure uses at
least three bins. For the count procedure supply the counts starting at zero.
Use the same error budget throughout. If you compute several separate
procedures and plan to select among them, allocate their errors in advance.
When rejection occurs the reported lower value is set to zero. Failing to
reject need not imply that a generating model in the class exists.

The time procedure accepts positive decimal strings, fractions or the actual
values of binary floating-point inputs. It assumes exact times, without
detector error. Pilot observations are excluded from its argument. By default
it spends half of delta on the epoch KL box and half on the three fixed
shifts in Section 19. The optional joint=False uses only the box. For from_counts
the full error budget goes to the box. The new procedures share the two-bin
and matrix computations with the Hoeffding baseline below.

The reference implementation brackets the elementary functions with Python
Decimal exp and ln at increasing precision, taking one representable step
outwards on inputs and results, and returns to rational endpoints. KL
inversion brackets each outer endpoint by bisection. Each outer endpoint
moves only when the lower divergence bound exceeds the upper threshold.
The inversion endpoints increase with the empirical mean. This allows an
interval for that mean. Empty observed bins are permitted. The rational
pivots and interval radii are applied at unit clock rate. The library of
candidate rates in Figure 2b illustrates sensitivity. It is not used to
select a result on the inference sample.

### A counter with no observed durations

For the procedure called Counts, contrast in Figure 2, use the following.

```python
from pulse import improved_counts, contrast

print(improved_counts(10000, [3082, 2923, 1898, 1054]))
# lower = 5409/2000, prefix = 2, reason = contrast, reject = False
print(contrast(10000, 3082, 2923, error="0.025"))
```

The first call splits the total 0.05 error budget equally between the growing
KL procedure and the single contrast. It keeps any matrix rejection flag.
The second computes the scalar component alone, at its own stated error
allowance. The shift 20 and weight 1/4 are fixed before sampling. Neither
requires the true network parameters. Use the combined procedure with a
growing prefix for consistency. The two-bin component alone can saturate.
The illustration above uses a rounded histogram, so it is distinct from the
probability comparison over all random histograms in Section 18.

### Figure 2 and simulation design

Run `python sampling.py` inside `calculations` to regenerate the second vector figure
and the printed table. The seeds are 5170441 and 100039. Panel a uses 256
independent streams of 262144 periods, each observed at the 22 grid points
specified in GRID. Panel b uses 256 fresh streams of 100000 periods for a
paired comparison of separate choices of virtual rate. Its pilot procedure
uses the first 512 turns to match three times the mean two-count score to
twice the mean one-count score, and retains the other 99488 turns.
Changing time units rescales the pilot rate inversely. The five columns of
medians in panel a are counts with the equal-width box, counts with the KL
box, counts with the combined contrast, exact times with the KL box, and exact
times with the joint procedure. At 10000 turns these medians are 0.48170,
1.07075, 2.70165, 1.49115 and 3.99650. The baseline curve is the computable
conservative bound. Section 18 compares against even the exact optimization
over the full equal-width box.

At each jump the probability of going right is 0.9. Each left jump requires
one additional right jump. A negative-binomial draw gives the failures
before three successes. Repeat for the additional successes until none are
owed. Conditional on the total number of jumps, one gamma draw gives the
period. This has no time discretization or finite cutoff on the number of
returns. Poisson readings for panel a are generated on the same durations.
The plots use floating-point calculations, not certified numerical endpoints.
Independent interval checks on selected records are in verify_extensions.py.

The shifts 1, 4 and 16 were selected after exploratory calculations with
separate data. The concentration guarantees hold for each preassigned
procedure and are time-uniform. Pointwise spread across simulations is not
a confidence interval. The population variance benchmark is known for this
synthetic model only. Crossing it on a discrete grid is not a general sample
size guarantee. Shifts are fixed, so the added scalar statistic alone need
not be consistent. The growing matrix prefixes supply consistency.

### Hoeffding baseline for one counter


For the baseline in Section 18, choose one rate before collecting independent turns.
Keep the number of turns with each tick count from 0 up to m-1. Include
all other turns in the total n. Fix delta across sample sizes and specify m
as a deterministic function of n. Retain earlier counts to recover newly
included bins. For consistency let m tend to infinity.
The default example grows slowly to limit the size of the matrices.

```python
from confidence import lower, prefix_length
n = 10**6
counts = [308155, 292342, 189830, 105419, 54030]
assert len(counts) == prefix_length(n)
score = lower(n, counts, delta="0.05")
print(score)  # 2918597/1000000
```

This is a rounded population histogram from the three-state example with
clock rate 4. It illustrates arithmetic only. It gives no estimate of power.
The bound can be zero even for a large n. An empty observed bin is allowed.

The function returns a Python Fraction and needs only the standard library.
It uses time units in which the counter rate is one. For a given histogram,
changing from unit rate to r applies the same diagonal congruence to both
matrices, with diagonal entries r^(-(i+1)/2) for zero-based indices i.
Thus the population quotient is unchanged. The interval construction always
uses the unit-rate coordinate system.

The log routine scales its argument by powers of two to 1 <= x <= 2.
For z=(x-1)/(x+1) it sums the first k terms of twice the atanh series,
bounding the remainder by 2 z^(2k+1)/((2k+1)(1-z^2)). The box radius is
rounded up. Power series intervals are rounded outwards on a dyadic grid.
For each prefix use the row sums of the entrywise radii as diagonal
corrections, as in (40). Rational positive pivots test X+ and then
(j/n) X+ - Y- in bisection over j from 0 to n^2. The maximum certified
value over all prefixes is also compared with (7) on the same box, using
-log(lower_p0) for alpha and lower_p1/upper_p0 for d. This uses no extra
error budget. The result is rounded down to mesh 1/n and capped at n.

### Reconstructing Figure 1

For the three-site example at twice its original affinity, the target is
H(s)=(5(s+10)+4 sqrt((s+4)(s+16)))/82. In Section 14 the edge value is
h=9/41 and the mass of sigma is 8/41, including 3/82 at 1/4.
Its moments satisfy `a_i - 4 a_(i+1) = [t^(i+1)](1-H(-t))`.
For two matched moments the positive node is a_2/a_1 = 29/128.
The masses of rho_1 at zero and that node are 136/1189 and 9/1189.
These give the rates in Section 4. The rational checks extend to order 16.

### Known tail rate

The optional argument `decay` of `gram` fixes the tail rate. With it,
`ratio=q` also restricts the ratio of convergence radii from Section 12.
The augmented functional uses the interval [0,C] with C=q/decay. The local
positivity tests are the truncated Hausdorff conditions. For degree 2d test
squares of degree at most d and x(C-x) times squares of degree at most d-1.
For degree 2d+1 test x and C-x times squares of degree at most d. These
follow from the Markov-Lukacs decomposition for interval polynomials.
Strict positivity of every nonempty matrix is required.

## Further checks

* `verify_extensions.py` checks the mixture example by numerical
  integration at seven arguments, four inverse star constructions, 12
  three-count reductions, 36 grouping identities, the Erlang example,
  1000 endpoint comparisons and selected sequential estimates. Numerical
  examples cannot verify a universal theorem or establish power for other laws.
* `sampling.py` prints the full Figure 2 grid and sensitivity comparison.
  The independent replicates are generated locally. No files are fetched.

* `certify.py` uses only rational arithmetic and the Python standard library.
  Symmetric elimination and bisection bracket the sharp moment bounds for
  p=2 through 16. It constructs exact rational reciprocal waiting transforms
  at twice the original affinity using the shifted moment matrices. It checks
  the edge equation, positivity, the transformed series and the one-leaf
  rates in Section 4. The endpoint moment problem uses the odd rule through
  degree 2d. Root finding is unnecessary for the certificates.
* `verify.py` uses 96-digit arithmetic. It computes nonuniform examples with
  one to four ring sites, eliminating distinct reversible leaves. It checks
  the tilted determinant against the full generator including the side
  states. In 44 mixed-data tests it realizes new finite rings at an affinity
  between the computed infimum and the input cost. It then checks the
  recovered observations, the two clock formula, the exact tail criterion,
  and the homogeneous moment gaps at three spectral ratios.
* `clocks.py` adds 28 constructions with repeated positive nodes, checks
  the tilted waiting laws by recomputing count probabilities, and integrates
  the two homogeneous spectral densities independently of the determinant.
  It checks the single-clock binomial transform with a separate series
  recurrence, both parity blocks against the symmetric matrix, and the
  polynomial products in the proof. It recomputes the table in Section 12
  at both 130 and 185 decimal digits. This is numerical evidence only.
* `confidence.py` checks rounding, grid search, exception handling and 30
  pairs of matrix enclosures against independent population series. Its
  self-tests use mpmath. The lower bound itself needs no external package.
* `figure.py` uses 80-digit calculations for the two plotted comparisons.
  The samples illustrate the general results. They do not prove the
  asymptotic rate or the universal realization statements.
* `cost.py` is a numerical reference implementation. Positivity decisions
  may be sensitive near the boundary, particularly with many nearly
  coincident clock rates. Increase precision and examine the margins. The
  infimum for exact inputs is not a confidence limit for sample estimates.
  Use `certify_clock.py` for Sections 17 and 19 with finite samples.

All examples are synthetic. No empirical data or external services are needed.
