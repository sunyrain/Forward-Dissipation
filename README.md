# When forward cycle times determine dissipation

Jiangjie Qiu · Yaotian Yang · Honghao Chen

Department of Chemical Engineering, Tsinghua University

[**Zenodo preprint**](https://doi.org/10.5281/zenodo.25220876) · [PDF · v8](Forward_Dissipation_v8.pdf) · [中文导读](docs/zh.md) · [Reproduce](#reproduce-the-results) · [Lean proofs](lean/README.md) · [Data](data/README.md) · [Cite](#citation-and-versions)

**Two motors can have the same first eight moments of forward cycle time and the same tail decay rate. Yet one produces twice as much entropy per turn.** How can a stopwatch tell them apart?

For finite Markov rings with reversible side states, the complete distribution of forward turn times determines dissipation. A finite list of moments can give a sharp lower bound equal to the true value while leaving **every higher value possible**. A bound on the number of hidden states changes what we can infer.

Run the [two-motor example](anc/eight_moments.py) from the repository root with Python 3.10 or newer. It uses only the standard library.

```sh
python anc/eight_moments.py
```

The script prints the moments as exact fractions. The first difference appears at order nine for this pair.

## What the detector sees

![A three-site ring with a reversible side state H at site 2. A path reaches net displacement +3 after a visit to H and one backward step.](docs/turn.png)

Start the clock at site 1. A forward step adds one, a backward step subtracts one, and the detour from 2 to H and back takes time without advancing the count. In the example the net position goes **0 → 1 → 0 → 1 → 2 → 3**. The first return to position 0 leaves the clock running. It stops at the first arrival at +3. The detector reports only the elapsed time $\tau$.

The model is a finite, continuous-time Markov ring. Each reversible side network attaches to just one ring site. On edge $i$ the forward and reverse rates are $u_i$ and $w_i$. The **affinity** $A$ measures the entropy produced per net turn in units of $k_{\mathrm B}$.

$$
A=\sum_{i=1}^{n}\log\frac{u_i}{w_i}>0,
\qquad
\frac{\dot S_{\mathrm{tot}}}{k_{\mathrm B}}=\frac{A}{\mathbb E[\tau]}.
$$

## Eight exact moments, three answers

Take a three-site ring with forward rate 9 and reverse rate 1 at every site. Its affinity is $A_0=6\log 3\approx6.591674$. Withhold the rates and give three observers the **same first eight moments** of the turn time. What changes is what they know about the motor.

| Independent knowledge | All compatible affinities | Why |
| --- | --- | --- |
| The network is finite, with no size bound | $(A_8,\infty)$ with $A_8\approx6.591671$ | Theorem 1 gives the infimum. No finite motor attains it. |
| Three ring sites, any finite number of reversible side states | $[A_0,\infty)$ | The mean and variance force the lower endpoint. Theorem 3 realizes every higher cost. |
| Three ring sites, no side states | Only $A_0$ | Four moments already suffice in the bare-ring class. |

The first observer's lower bound is within three millionths of the true cost. The second observer attains it exactly, yet **cannot exclude any larger cost**. Even specifying the original tail decay rate $\lambda=4$ leaves the second row unchanged.

## Where can the extra dissipation hide?

A stronger forward bias reduces backtracking. A reversible detour can make the wait between ring jumps longer. The detector records their combined effect. The additional entropy is produced on the driven ring.

First match just two moments. Give each ring site one reversible leaf and change the ratio of forward to reverse ring rates from 9 to 81. Section 4 gives explicit rates with these properties.

| Motor | Mean ring jumps per turn | Mean wait per ring jump | Mean turn time | Variance of turn time | Affinity |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bare ring | $15/4$ | $1/10$ | $3/8$ | $15/256$ | $6\log 3$ |
| One leaf per site | $123/40$ | $5/41$ | $3/8$ | $15/256$ | $12\log 3$ |

To match **eight** moments at twice the cost, a different motor uses four leaves per site. Each time we ask for more moments, we can build a new finite competitor. Section 14 proves that for a fixed target and ring length the minimum total number of side states needed to maintain a higher cost and the same tail rate grows linearly with the list length.

[![Left panel shows the gap between the true affinity and the lower bound shrinking as more moments are matched. Right panel shows higher-cost models separating from the original near the tail edge.](docs/cost.png)](figures/cost.pdf)

**Left** — The sharp lower bound approaches the original cost rapidly. **Right** — The warm curves match 2, 6 or 16 moments of the original ring. They separate near the edge of the moment generating function $M(t)=\mathbb E[e^{t\tau}]$. Every step to the right on the horizontal axis divides the distance to the edge by ten.

## What finally distinguishes the two motors?

**No single finite competitor at a different cost can match all the moments at once.** The difference becomes visible when we give very long turns more weight. Section 5 identifies the cost from the value of $M$ at its convergence boundary.

$$
\lambda=\sup\{t:M(t)<\infty\},\qquad A=2\log M(\lambda).
$$

Both example motors have $\lambda=4$. The first gives $M(4)=27$ and the second gives $M(4)=729$. Since $729=27^2$, the second motor produces exactly twice the entropy. [Figure 1](figures/cost.pdf) · [Exact checks](anc/certify.py)

The distinction matters for experiments. Measuring the entire law is an idealization. An independent bound on hidden states gives a second way to identify the cost.

Suppose the ring has at most $m\ge 3$ sites and at most $d$ reversible side states **in total**. One query gives one exact population quantity, such as the next moment of $\tau$, a Laplace value $\phi(s)=\mathbb E[e^{-s\tau}]$, or the next derivative at a previously queried rate. The next query can depend deterministically on earlier answers.

| What is known in advance | Minimum queries in the worst case | Example with $m=3$ |
| --- | ---: | --- |
| No side states | $m+1$ | 4 queries |
| At most $d\ge 1$ side states | $m+2d+2$ | 7 queries for $d=1$ |
| No bound on side states | No finite number suffices | Even fixing the length and tail decay rate leaves the cost unbounded above |

Theorem 2 gives this threshold. With just one allowed side state, [two four-state networks](anc/budget.py) have **the same first six moments** but affinities of approximately 13.80546 and 16.59623. Their seventh moments differ. Appendix A works out this pair. Sections 9–10 prove the lower bound for arbitrary deterministic adaptive protocols.

## What can a finite experiment establish?

Seven queries here mean seven exact population statistics. A detector that observes seven turns has seven random samples. Sections 17–20 give lower confidence limits that remain valid as more independent turns arrive.

In [Figure 2](figures/sampling.pdf), we simulated the three-site motor. The exact mean and variance alone give a lower bound of **4.8** without a size constraint. Using the recorded durations, the median lower confidence limit first exceeded 4.8 at **32,768 turns** on the plotted grid. At that point, 188 of 256 simulated streams exceeded the benchmark. This crossing depends on the motor and the observation scheme. [Simulation design and data](data/README.md)

## Reproduce the results

| Goal | Command from the repository root | What to look for |
| --- | --- | --- |
| Compare the two motors | `python anc/eight_moments.py` | Equal first eight moments, unequal ninth moments, critical values 27 and 729 |
| Bracket the sharp endpoints | `python anc/certify.py` | Both bounds in the row `p= 8` round to 6.591671 |
| Check the paper and stored tables | `python verify_revision.py` | Polynomial identities and all 32 simulation summaries |
| Rerun the study in temporary storage | `python verify_revision.py --full` | Both figures regenerated and six CSV files compared with their originals |
| Replay the formal proofs | `python lean/check.py --fetch` | [Build, axiom audit and kernel checks](lean/checks.txt) |

The first two commands use the Python standard library. For the paper checks and complete study, use Python 3.12 with assertions enabled and install the dependencies with `python -m pip install -r anc/requirements.txt`. The Lean check uses [its own toolchain](lean/README.md#reproduce). The [manual workflow](.github/workflows/verify.yml) lists the same checks for Linux.

<details>
<summary>Regenerate the figures, all four data tables and the paper</summary>

```sh
python -m pip install -r anc/requirements.txt
python anc/reproduce.py
python data/export_tables.py
python verify_revision.py
```

The full study reproduces the two manuscript figures and prints the [reference output](anc/checks.txt). The export script overwrites the four CSV tables. All examples are synthetic. See the [worked examples](anc/README.md#work-with-your-own-population-inputs) and [confidence procedures](anc/README.md#sequential-inference-and-class-exclusion).

Run `pdflatex paper.tex` three times to build the [manuscript source](paper.tex) with the supplied figures and embedded bibliography. The `accsupp` package preserves overbars when copying the two-model identities from a compatible PDF reader. Run `python docs/illustrations.py` to regenerate the README graphics.

</details>

### What Lean verifies

[Seven Lean modules](lean/README.md#scope-of-each-proof) cover selected results. They include the exact agreement through derivative eight and separation at nine, a [four-state reversible path](lean/ForwardDissipation/Chain.lean) at each ring site realizing the same transform as the four-leaf example, and the degree argument behind the hidden-state lower bound. The stochastic derivation of the transforms and the optimal adaptive query count still rely on the mathematical proofs in the paper.

## Reading guide

| Question | Sections | Computation |
| --- | --- | --- |
| Which costs fit a finite list? | 2, 5–7 | [Sharp endpoint and realization](anc/cost.py) |
| How do hidden states change reconstruction? | 3, 8–11, Appendix A | [Exact ambiguity](anc/budget.py) |
| Which sequences of clock rates recover the cost? | 12–13 | [Clock designs](anc/clocks.py) |
| What can the full distribution and its tail identify? | 4, 14–15, 21 | [Mixtures and hidden costs](anc/verify_extensions.py) |
| How do side excursions change the fluctuation bounds? | 16 | [Cumulants](anc/fluctuations.py) |
| What can a finite sample establish? | 17–20 | [Timing observations](anc/certify_clock.py) · [Pulse counts](anc/pulse.py) |

### Companion research note

[**One bit per turn for forward dissipation**](companion/extensions.pdf) · [Assumptions and reproducible examples](companion/README.md)

The companion note asks what a detector can recover if it retains only one bit per turn or groups all counts above a cap. The near-stall risk results assume bounded network size and rates and a fixed number of completed turns.

### Related work

The bare-ring threshold for $3\le n\le m$ is due to [EDGE-Public 478, Theorems L1–L2](https://github.com/LUOLINGc325/EDGE-Public/blob/e8c8bff0bca32ec571aef5a1fe9fbc52a1880491/papers/unicyclic-passage-inverse-geometry/paper.md?plain=1#L990-L1082). Section 16 compares with [Li and Yeroushalmi's bare-ring fluctuation bounds](https://github.com/brandonlign/first-passage/blob/2969fc12c4dd505bc0089cf03a950e9d5b83ce81/paper/main.tex#L251-L280). Related inverse problems include [inference from a resolved transition pair](https://github.com/cct1123/markov-thermodynamic-identifiability/blob/710b992dc8b34c449e994a37bf899f3af149a8db/manuscript/main.tex#L287-L299) and [hidden Markov realizations](https://arxiv.org/abs/2609.14623v2).

## Citation and versions

Jiangjie Qiu, Yaotian Yang and Honghao Chen (2026). *When forward cycle times determine dissipation*. Zenodo, preprint. [doi:10.5281/zenodo.25220876](https://doi.org/10.5281/zenodo.25220876)

[BibTeX](docs/citation.bib) · [Citation metadata](CITATION.cff) · [Code and data for v8](https://github.com/sunyrain/Forward-Dissipation/tree/v8)

The manuscript in the GitHub **v8** snapshot is identical to **v1** on Zenodo, the first deposit on 15 December 2026. Use the DOI above to cite this version. The [all-versions DOI](https://doi.org/10.5281/zenodo.25220875) tracks the latest deposit.

The [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/) for this deposit applies to the main PDF only.

Previous versions with their matching source and code are available for [v7](https://github.com/sunyrain/Forward-Dissipation/tree/bfca189d2fc3841212cab0a69079f1e8e717475f) and [v5](https://github.com/sunyrain/Forward-Dissipation/tree/9c41b53e9c7370a61379f8044ad33ca061f44e57).
