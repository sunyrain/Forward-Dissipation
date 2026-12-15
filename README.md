# When forward cycle times determine dissipation

Jiangjie Qiu · Yaotian Yang · Honghao Chen

Department of Chemical Engineering, Tsinghua University

[**Read the manuscript · v8 (PDF)**](Forward_Dissipation_v8.pdf) · [中文导读](docs/zh.md) · [LaTeX](paper.tex) · [Lean proofs](lean/README.md) · [Code and examples](anc/README.md) · [Simulation data](data/)

**Can a sharp lower bound equal the true dissipation and still leave room for twice as much?** Yes. Take a motor moving around a three-site ring. A second motor can match its mean turn time, variance and even its first eight moments while producing twice as much entropy per turn. The two motors can also share the same tail decay rate.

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
| The network is finite | $(A_8,\infty)$ with $A_8\approx6.591671$ | Theorem 1 gives an open half-line. |
| Three ring sites, any finite number of reversible side states | $[A_0,\infty)$ | The mean and variance force the lower endpoint. Theorem 3 realizes every higher cost. |
| Three ring sites, no side states | $\{A_0\}$ | Four moments already suffice in the bare-ring class. |

The first observer's lower bound is within three millionths of the true cost. The second observer attains it exactly, yet **cannot exclude any larger cost**. Even specifying the original tail decay rate $\lambda=4$ leaves the second row unchanged.

## Where can the extra dissipation hide?

A stronger forward bias reduces backtracking. A reversible detour can make the wait between ring jumps longer. The detector records their combined effect. The additional entropy is produced on the driven ring.

First match just two moments. Give each ring site one reversible leaf and change the ratio of forward to reverse ring rates from 9 to 81. Section 4 gives explicit rates with these properties.

| Motor | Mean ring jumps per turn | Mean wait per ring jump | Mean turn time | Variance of turn time | Affinity |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bare ring | $15/4$ | $1/10$ | $3/8$ | $15/256$ | $6\log 3$ |
| One leaf per site | $123/40$ | $5/41$ | $3/8$ | $15/256$ | $12\log 3$ |

To match **eight** moments at twice the cost, a different motor uses four leaves per site. Each time we ask for more moments, we can build a new finite competitor. Section 14 proves that for a fixed target and ring length the minimum total number of side states needed to maintain a higher cost and the same tail rate grows linearly with the list length.

The [Lean verification](lean/README.md) gives another realization with a four-state path at each site. It proves that the two explicit transforms have identical derivatives through order eight and different ninth derivatives. It also checks the degree argument behind the lower bound. The [scope and hypotheses](lean/README.md#scope-of-each-proof) identify which steps still rely on the paper.

[![Left panel shows the gap between the true affinity and the lower bound shrinking as more moments are matched. Right panel shows higher-cost models separating from the original near the tail edge.](docs/cost.png)](figures/cost.pdf)

**Left** — The sharp lower bound approaches the original cost rapidly. **Right** — The warm curves match 2, 6 or 16 moments of the original ring. They separate near the edge of the moment generating function $M(t)=\mathbb E[e^{t\tau}]$. Every step to the right on the horizontal axis divides the distance to the edge by ten.

## What finally distinguishes the two motors?

**No single finite competitor at a different cost can match all the moments at once.** The full timing law reveals the value of $M$ at its convergence boundary. With $\lambda=\sup\{t:M(t)<\infty\}$, Section 5 proves $A=2\log M(\lambda)$. The original and doubled-cost examples have the same $\lambda$ but critical moments 27 and 729. [Figure 1 (PDF)](figures/cost.pdf) · [Exact checks](anc/certify.py)

The distinction matters for experiments. Measuring the entire law is an idealization. An independent bound on hidden states gives a second way to identify the cost.

Suppose the ring has at most $m\ge 3$ sites and at most $d$ reversible side states **in total**. One query gives one exact population quantity, such as the next moment of $\tau$, a Laplace value $\phi(s)=\mathbb E[e^{-s\tau}]$, or the next derivative at a previously queried rate. The next query can depend deterministically on earlier answers.

| What is known in advance | Minimum queries in the worst case | Example with $m=3$ |
| --- | ---: | --- |
| No side states | $m+1$ | 4 queries |
| At most $d\ge 1$ side states | $m+2d+2$ | 7 queries for $d=1$ |
| No bound on side states | No finite number suffices | Even fixing the length and tail decay rate leaves the cost unbounded above |

Theorem 2 gives this threshold. With just one allowed side state, [two four-state networks](anc/budget.py) have **the same first six moments** but affinities of approximately 13.80546 and 16.59623. Their seventh moments differ. Appendix A works out this pair. Sections 9–10 prove the lower bound for arbitrary deterministic adaptive protocols.

**A query is an exact statistic.** Seven observed turns are seven random samples. Estimating a statistic from them introduces uncertainty, handled separately in Sections 17–20.

## Try the calculation

From the repository root, run the rational checks with the Python standard library.

```sh
python anc/certify.py
```

The row marked `p= 8` brackets the endpoint above. The final lines verify the doubled-cost constructions. To reproduce the six-moment ambiguity and run the full study, use Python 3.12 with assertions enabled.

```sh
python -m pip install -r anc/requirements.txt
python anc/budget.py
python anc/reproduce.py
python data/export_tables.py
python verify_revision.py
```

The last script checks the two-motor example and tests the polynomial argument on the two- and eight-moment constructions. The full run regenerates the two manuscript figures and prints the [reference output](anc/checks.txt). The export script rebuilds four CSV tables. All examples are synthetic. [Figure 2](figures/sampling.pdf) compares finite-sample lower confidence limits from tick counts or exact durations across 256 streams per panel. See the [worked examples](anc/README.md#work-with-your-own-population-inputs) and [confidence procedures](anc/README.md#sequential-inference-and-class-exclusion).

Run `pdflatex paper.tex` three times to build the manuscript using the supplied figures and embedded bibliography. The `accsupp` package preserves overbars when copying the two-model identities from a compatible PDF reader. Run `python docs/illustrations.py` to regenerate the two README graphics.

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

### Context and earlier versions

The bare-ring threshold for $3\le n\le m$ is due to [EDGE-Public 478, Theorems L1–L2](https://github.com/LUOLINGc325/EDGE-Public/blob/e8c8bff0bca32ec571aef5a1fe9fbc52a1880491/papers/unicyclic-passage-inverse-geometry/paper.md?plain=1#L990-L1082). Section 16 compares with [Li and Yeroushalmi's bare-ring fluctuation bounds](https://github.com/brandonlign/first-passage/blob/2969fc12c4dd505bc0089cf03a950e9d5b83ce81/paper/main.tex#L251-L280). Related inverse problems include [inference from a resolved transition pair](https://github.com/cct1123/markov-thermodynamic-identifiability/blob/710b992dc8b34c449e994a37bf899f3af149a8db/manuscript/main.tex#L287-L299) and [hidden Markov realizations](https://arxiv.org/abs/2609.14623v2).

[v7 manuscript and code](https://github.com/sunyrain/Forward-Dissipation/tree/bfca189d2fc3841212cab0a69079f1e8e717475f) · [v5 manuscript and code](https://github.com/sunyrain/Forward-Dissipation/tree/9c41b53e9c7370a61379f8044ad33ca061f44e57)
