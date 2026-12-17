# Lean checks for forward dissipation

[Manuscript](../Forward-Dissipation.pdf) · [Run log](checks.txt)

**The two explicit cycle-time transforms agree through derivative eight at zero and differ at derivative nine.** Lean proves this for real functions, with exact constants. The checks cover selected parts of the paper. The stochastic derivation of the transforms and the full set of five main theorems remain outside this formalization.

## Start with the two clocks

[Eight.lean](ForwardDissipation/Eight.lean) uses the moment-generating variable $t=-s$. Let $x$ and $y$ be the smaller roots of the one-step quadratics with odds 9 and 81. Each turn has three steps in the homogeneous reduction, so the transforms are $x^3$ and $y^3$. Here a step means first passage to the next ring site in the forward direction, including any backward excursions.

The proof of `contact_order` reduces the difference to

$$
(y^3-x^3)K(t)=t^9\,893352321(161t-640)(y^2+xy+x^2).
$$

Both $K$ and the coefficient multiplying $t^9$ on the right are analytic and nonzero at zero. This proves the exact order of contact without estimating tiny differences numerically. The two discriminants first vanish at $t=4$, where the transforms are 27 and 729. The per-turn affinities are $6\log 3$ and $12\log 3$.

[Chain.lean](ForwardDissipation/Chain.lean) gives a separate realization of the second rational clock. At each of the three ring sites put a path of four hidden states with the positive rational rate pairs listed in `four`. The proof verifies detailed balance on each path, the signs of the elimination denominators through the edge, and equality of the reduced expression with the second clock. The paper uses four leaves per site. The realization in the Lean file uses the same number of hidden states in a different geometry.

## Scope of each proof

| Paper | Lean entry points | Conclusion and hypotheses |
| --- | --- | --- |
| §§2–4 | [Opening](ForwardDissipation/Opening.lean) · `first_four`, `cumulants`, `variance_test`, `cubic_unique` | Exact raw moments and cumulants of the reference transform. The three-site variance test reduces to $B\ge6\log 3$. Any competing analytic transform obeying the bare cubic equation and matching these four moments has this cost. |
| §§4–6, 14 | [Eight](ForwardDissipation/Eight.lean) · `eight_moments`, `edge`, `cost` and [Chain](ForwardDissipation/Chain.lean) · `witness` | Explicit real transforms, positive rates and reversible paths. The connection to the hitting-time law uses the paper's homogeneous first-passage equation. |
| §§8, 14 | [Elimination](ForwardDissipation/Elimination.lean) · `known_cost`, `different_costs`, `fixed_list` | Polynomial congruences for a common jet. Each repetition of a node requires matching one further derivative. The discriminant of one model has a simple root in the unknown-cost argument. |
| §§8, 14 | [Observations](ForwardDissipation/Observations.lean) · `side_states`, `fixed_design` | A second proof starts from actual derivatives of two analytic functions satisfying their quadratic identities locally. It uses the same degree bounds and simple root. |
| §21 | [Tail](ForwardDissipation/Tail.lean) · `ceiling`, `construct`, `one_leaf_iff`, `three_sites` | For the positive-measure constraints, feasibility is exactly $L\mu<N$ and $B\ge4N\operatorname{artanh}(L\mu/N)$. Here $L$ is the tail rate. The converse gives an explicit clock with at most one leaf per site. |
| §§2, 17, 19 | [Sampling](ForwardDissipation/Sampling.lean) · `upper_infinite`, `bounded_score`, `direct_test`, `pilot_rule` | Uniform coverage forces an infinite upper limit with probability at least $1-\delta$ under the stated setwise approximation hypothesis. The three-count score and its equality condition are checked separately. |
| [Network draft](../research/README.md) | [Networks](ForwardDissipation/Networks.lean) · `two_turn_gap`, `leaf_factor`, `seed_rank` | Eleven scalar lemmas on rates, transforms and the query seed. The stochastic and implicit-function arguments remain external. |

**Reading the degree bound.** If the numerator degrees are at most $m+r,m+s$ and the denominator degrees at most $r,s$, different costs imply $p+1\le2(m+r+s)$. The extra observation is the known value at zero. For equal ring lengths $m=n$ this gives $s\ge\max(0,\lfloor p/2\rfloor+1-n-r)$. The passage from denominator degree to the number of hidden states uses the model reduction in the paper. Taking $r=s=d$ proves the **sufficient fixed design** of $2(m+2d)$ observations.

**Remaining dependencies.** These proofs do not derive the spectral reduction from continuous-time Markov chains, prove the general positive-measure or quadrature constructions, establish the optimal adaptive threshold, or formalize the approximation theorem, recovery transition, semi-Markov characterization, all-order cumulant bounds or confidence-sequence coverage. In particular the upper-limit theorem assumes the approximation property of observation laws. The companion note is separate.

### Interpreting the clock and the tail bound

The reference mean is $3/8$, the variance is $15/256$ and the third cumulant is $177/8192$. A sharp lower bound on the per-turn affinity need not identify the affinity uniquely. The ninth derivative separates this particular pair. The example gives no universal nine-moment identification rule.

For the positive-measure construction in [Tail.lean](ForwardDissipation/Tail.lean), put $M=H'(0)$ and $T=(1-H(-L))/L$. With $0<M\le T$, choose

$$
a=\frac{MT}{2T-M},\qquad b=\frac{M(T-M)}{2T-M},\qquad
x=\frac{2T-M}{2TL}.
$$

Then $H(s)=1+s(a+b/(1+sx))$ has the prescribed derivative and value at $-L$, with $a>0$, $b\ge0$ and $0<Lx<1$. Equality $M=T$ gives a bare ring. Otherwise one leaf at each ring site suffices.

## Reproduce

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with Lake, Git and Python 3.10 or newer. The [manifest](lake-manifest.json) locks Mathlib and transitive dependencies. From the repository root, the first run can download the required Mathlib cache.

```sh
python lean/check.py --fetch
```

For later runs use `python lean/check.py`. If Lean is outside the search path, add `--lean-bin` followed by the directory containing the Lean and Lake executables. With dependencies present, the underlying checks can also be run in the `lean` directory.

```sh
lake --wfail build
lake env lean Audit.lean
lake env leanchecker -v ForwardDissipation.Eight
```

The Python command repeats the last step for every proof module, one process per module. [Audit.lean](Audit.lean) checks dependencies of all project declarations and accepts only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses the installed Lean kernel with imported dependencies. The [log](checks.txt) includes compiler-generated declarations in the audit total, while the final count reports explicitly written theorems and private lemmas.
