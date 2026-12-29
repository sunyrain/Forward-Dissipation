# When forward cycle times determine dissipation

**Jiangjie Qiu · Yaotian Yang · Honghao Chen**<br>
Department of Chemical Engineering, Tsinghua University · 15 December 2026

**29 December 2026 · [Two gaps with three states and forward rank at most two](research/2026-12-29/rank-two/Two-Gaps-at-Rank-Two.pdf)** · [中文导读与复算](research/2026-12-29/rank-two/README.md)

With exact times, at most three states and actual forward rank at most two, the working proof covers homogeneous limits and the decoupling equality. The full three-state case with rank increases remains open. [A separate correction](research/2026-12-29/rank-two/Elimination-Correction.pdf) replaces the matrix elimination in Sections 7 and 8 of the 28 December decoupling candidate. Both supplements are by Jiangjie Qiu and await independent review.

[Paper · 36 pages](Forward-Dissipation.pdf) · [LaTeX](source/main.tex) · [Reproduce](docs/README.md) · [Lean proofs](lean/README.md) · [Cite](CITATION.cff) · [Companion note](supplement/Forward-Dissipation-Companion.pdf) · [Zenodo · version 2](https://doi.org/10.5281/zenodo.25242186)

[Research notes](research/README.md) · [Experiments](experiments/README.md) · [Verification scope](docs/README.md) · [中文审读](research/Review.zh-CN.md) · [Verification record](research/verification/README.md)

**28 December 2026 · [Timing, missed events and finite samples](research/2026-12-28/README.md)** · [Timing resolution](research/2026-12-28/Timing-Resolution.pdf) · [Programmable offsets](research/2026-12-28/Clock-Offsets.pdf) · [Finite measurements](research/2026-12-28/Finite-Networks.pdf) · [Lipschitz recovery](research/2026-12-28/Lipschitz-Recovery.pdf)

Four working supplements by Jiangjie Qiu study observations of retained integer highs. In one state, sharing a clock and restarting it at every interval can have very different statistical costs. With at most $M$ hidden states, exact timing and uniform drift and irreducibility bounds, the squared risk for the normalized targets is at most $C/(n r^{2M-1})$ at retention $r\tau$. This is a sufficient rate. Independent mathematical review is pending.

**[Two hidden states and sparse passages](research/2026-12-28/two-state/Sparse-Two-State.pdf)** · [中文导读和复算](research/2026-12-28/two-state/README.md)

For exact timing with at most two states, 15 adjacent-gap transforms give squared risk at most $C/(nr^2)$ on the full compact class. With locally constant forward rank and count period, 15 single-gap transforms suffice for $C/(nr)$. A matching lower bound holds on classes containing the specified homogeneous paths. The general joint optimum in precision and retention remains open.

**[A rank change limits precision](research/2026-12-28/rank-change/Sparse-Jumps.pdf)** · [中文导读及两组检验](research/2026-12-28/rank-change/README.md)

The uniform $C/(nr)$ bound fails even for families of strictly positive two-state networks of count period one with known mean gap and unknown retention. On two explicit curves the minimax squared risk is of order $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$ for a stationary sequence. Independent restarts from the same marginal replace the last term by $(nr^3)^{-1}$. Together with the preceding upper bound this gives the optimal order $1/(nr^2)$ for $n\ge r^{-3}$ on any stated two-state envelope containing those curves.

**[Stable recovery through a change of count period](research/2026-12-28/period-change/Period-Change.pdf)** · [中文导读及复算](research/2026-12-28/period-change/README.md)

A change of count period alone preserves the uniform $C/(nr)$ squared risk bound on the stated two-state families. Local constancy of the forward rank suffices. The proof allows comparisons across periods and across ranks separated in the compact family. It uses fifteen one-gap Laplace values or a 1025-point integer grid with exact timing.

**[Sharp recovery near a loss of forward rank](research/2026-12-28/rank-contact/Rank-Contact.pdf)** · [中文导读及复算](research/2026-12-28/rank-contact/README.md)

The one-gap inverse is uniformly $1/2$-Hölder on the stated two-state compact families allowing changes of both rank and period. The theorem excludes rank-one two-state limits with both counted row sums constant across states. With exact consecutive gaps, the combined squared risk is at most $C\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$. This order is sharp on these families when they contain the two curves of the rank-change example. Independent mathematical review is pending.

**[Uniform recovery at a decoupled two-state limit](research/2026-12-28/decoupled/Decoupling.pdf)** · [中文导读及复算](research/2026-12-28/decoupled/README.md)

This adds the previously excluded two-state limits. On the full envelope of Theorem 3 with its stated margins, exact consecutive gaps have minimax squared risk of order $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$. For independent draws from the stationary marginal the order is $\min\{1,(nr)^{-1/2}\}$. At a decoupled point, the local transition occurs when $(O_{12}+O_{21})/\mathrm{tr}(U)=2/\sqrt v$. Boundary cases are listed separately. Independent mathematical review is pending.

**[A two-thirds recovery law for two locally regular families](research/2026-12-28/mixed/Mixed-Limits.pdf)** · [中文导读及复算](research/2026-12-28/mixed/README.md)

The two specified neighborhoods each have a Lipschitz one-gap inverse. Their union has optimal exponent $2/3$. With exact timing the corresponding squared risks on the union have orders $\min\{1,(nr)^{-2/3},(nr^2)^{-1}\}$ for a consecutive record and $\min\{1,(nr)^{-2/3}\}$ for independent stationary draws. The working draft includes explicit paths and full-record comparisons.

**[Short blocks for a finite hidden counter](research/2026-12-28/cycles/Period-Blocks.pdf)** · [中文导读及复算](research/2026-12-28/cycles/README.md)

For arbitrary hidden size, the count periods can control the required block length. Periods bounded by $D$ including limits give a sufficient length $2D$ with unknown retention and $2D-1$ with calibration. A fixed period $d$ gives $d+1$ and $d$ respectively, or $d$ for both if the forward matrix has rank $d$. The proof also treats families with several locally constant periods and gives finite designs and risk bounds.

**[Observation length across changing periods](research/2026-12-28/general-periods/General-Periods.pdf)** · [中文导读与复算](research/2026-12-28/general-periods/README.md)

With unknown retention, a block of $M$ consecutive gaps suffices on compact families of at most $M$ states whose forward matrices remain invertible. With arbitrary ranks, $2M-2$ suffices for $M\ge4$. The estimates are Lipschitz on the specified rate envelope. Four further working drafts separate the following settings.

- [Two gaps near generic driven rings](research/2026-12-28/rings/Two-Gaps.pdf) cover every fixed size and allow the period to drop to one.
- [Three gaps across rank and period changes](research/2026-12-28/three-gaps/Three-Gaps.pdf) suffice under a pair of span tests. These hold generically for every strongly connected support made of forward and zero-count edges with at least one forward edge.
- [Extra states in few phases](research/2026-12-28/localization/Phase-Localization.pdf) give lengths independent of the total period under the stated localization and unequal-rate conditions.
- [Phase windows at an aggregated base](research/2026-12-28/phase-windows/Phase-Windows.pdf) give a logarithmic dependence on period for fixed alphabet size and a primitive list of phase rates.

Each folder contains the source, a Chinese guide and a reproducible check. The lengths are sufficient bounds. Independent mathematical review is pending.

**[Adaptive records and critical two-state laws](research/2026-12-28/embedding/Critical-Embedding.pdf)** · [中文导读与复算](research/2026-12-28/embedding/README.md)

For the critical family with at most $N$ readings and $A$ adjacent pairs, the squared minimax risk has order $\min\{1,(Nr)^{-1/2},(Ar^2)^{-1}\}$ for a fixed schedule. Adaptive placement replaces the last term by $[r\min\{A,Nr\}]^{-1}$. Exact embeddings transfer the lower bounds to larger neighborhoods. Matching upper bounds apply to the stated small family and its images.

**[An unknown coarse clock](research/2026-12-28/calibration/Unknown-Clock.pdf)** · [中文导读与复算](research/2026-12-28/calibration/README.md)

For one physical state with independent Gaussian duration errors of fixed positive scale, unknown bias and variance, unknown mean and retention, and no calibration sample, order $r^{-8}$ readings are needed for a small fixed affinity error. Knowing the true mean reduces this to $r^{-6}$. The paper also treats finite reference samples and hard calibration budgets. The results concern individual durations and allow negative readings. Independent mathematical review is pending.

**[Spectral reflection with an unknown Gaussian clock](research/2026-12-28/spectral-clock/Clock-Reflection.pdf)** · [中文导读与复算](research/2026-12-28/spectral-clock/README.md)

Independent Gaussian duration errors with unknown offset and variance admit a calibration-free design using blocks through length $2M-1$. The paper gives a polynomial upper bound in the ratio of clock width to $r$. At width comparable to $r$, two consecutive durations in the full two-state class give squared risk at most $C\min\{1,(nr^2)^{-1}\}$. The assumptions include one affinity, compact rate, drift and cut bounds, and signed readings. The general powers are sufficient bounds.

**[A hidden time offset at a nilpotent forward rate](research/2026-12-28/hidden-offset/Hidden-Offset.pdf)** · [中文导读与复算](research/2026-12-28/hidden-offset/README.md)

For the full compact two-state class, 4866 distinct positive frequencies of one measured gap yield a uniform half-Hölder inverse, including zero direct first-passage coefficient. Near a balanced nilpotent point an unknown offset cancels a physical first variation. With signed Gaussian readings at fixed positive scaled variance, the local adaptive information from $A$ adjacent pairs among $N$ readings has order $r\min\{Nr,A[1+\log_+(Nr/A)]\}$ for $A>0$. The matching lower bound includes optional offset calibration. When the variance is fixed at zero the endpoint changes the rate.

**[Vanishing timing scatter on a fixed schedule](research/2026-12-28/vanishing-scatter/Vanishing-Scatter.pdf)** · [中文导读与复算](research/2026-12-28/vanishing-scatter/README.md)

Near the two-state nilpotent point, put $\delta=\min(1,(Nr)^{-1/2})$. Without calibration the independent-draw risk is of order $\delta^2+\delta\sigma$ for known Gaussian scatter $\sigma$, and $\delta^2+\min(\delta,\delta^{2/3}\sigma^{4/3})$ for an unknown scatter bounded by $\sigma$. The full fixed-schedule rate includes consecutive readings, a single omission and both reference channels. Longer separations do not improve the order.

**[Adaptive precision with a hard budget for pairs](research/2026-12-28/adaptive-precision/Adaptive-Precision.pdf)** · [中文导读与复算](research/2026-12-28/adaptive-precision/README.md)

In the local two-state experiment, both scatter and the budget for adjacent readings may shrink relative to the available record. The minimax rate accounts for how a selected reading changes the distribution of its follower. For example, with $q=r$, $N\asymp r^{-13}$ and $A\asymp r^{-8}$ without calibration, adaptive and fixed squared risks have orders $r^9/\log^2(e/r)$ and $r^6/\log^2(e/r)$ respectively. The adaptive order also holds without external randomness or with only expected budgets. Independent mathematical review remains pending.

**[Two gaps near every positive three-state ring](research/2026-12-28/three-rings/Three-Rings.pdf)** · [中文导读与复算](research/2026-12-28/three-rings/README.md)

For any compact set of positive three-state rings together with count-period-one reference models, two consecutive gaps suffice for a uniform Lipschitz estimate on a relative neighborhood. This includes homogeneous rings and perturbations breaking the count period. With at most three states, 27 suitable ordered frequency pairs give squared risk at most $C\min\{1,1/(nr^2)\}$ for the normalized target from one exact record. Period-two limiting networks with three states remain outside this theorem.

**[A sufficient length of $2M-3$](research/2026-12-28/one-fewer/One-Fewer.pdf)** · [中文与复算](research/2026-12-28/one-fewer/README.md) · **[Two gaps near the nilpotent period-two models](research/2026-12-28/nilpotent-pairs/Nilpotent-Pairs.pdf)** · [中文与复算](research/2026-12-28/nilpotent-pairs/README.md)

For $M\ge3$ and exact timing, the full compact envelope with at most $M$ states admits a Lipschitz inverse for the normalized target from words of length $2M-3$, including changes of rank and count period. At three states, two consecutive gaps already suffice near compact sets combining count period one, the three-rings and the period-two models with nilpotent forward matrix. The period-two case with a forward cycle remains outside the latter result. Both bounds are sufficient lengths under the stated measurement rules.

**[Two gaps near coupled two-phase counters](research/2026-12-28/two-phases/Two-Phases.pdf)** · [中文与复算](research/2026-12-28/two-phases/README.md)

The preceding two-gap result extends to three-state count-period-two references with a forward cycle when the kernel line is coupled. Two explicit, inequivalent rate matrices have the same joint law of every retained gap sequence and the same base dissipation $(8/17)\log 2$. This result leaves fully decoupled limits and mixed comparisons with true two-state period-two models to a separate analysis.

**[Two gaps at decoupled limits](research/2026-12-28/collapsed/Collapsed-Phases.pdf)** · [中文与复算](research/2026-12-28/collapsed/README.md)

Read the [correction to Sections 7 and 8](research/2026-12-29/rank-two/Elimination-Correction.pdf) with this version. A candidate extension for independent review adds decoupled three-state period-two limits and true two-state period-two references with $ad\ne b\beta$. It allows changes of rank nearby. The two-gap result on this mixed class does not cover all decoupled limits. The algebra checks leave the analytic order comparisons for review.

**25 December 2026 · Single-author supplement, version 3** · [What one forward turn can identify](research/Forward-Turns.pdf) · [One-law results and checks](research/one-law/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25628940)

With at most two physical states and independent retention of completed record passages, the exact law of one visible waiting time identifies both retention and affinity in the single-affinity model. The note gives 15 explicit Laplace nodes, a certificate from 31 moments and a numerical sensitivity check. For general finite networks the [earlier two-law result](research/retention/README.md) identifies retention. Independent mathematical review is pending. The three-author paper above is unchanged.

**Two motors can have the same first eight moments of forward cycle time and the same tail decay rate. Yet one produces twice as much entropy per turn.** How can a stopwatch tell them apart?

For finite Markov rings with reversible side states, the complete distribution of forward turn times determines dissipation. A finite list of moments can give a sharp lower bound equal to the true value while leaving **every higher value possible**. A bound on the number of hidden states changes what we can infer.

Run the [two-motor example](calculations/eight_moments.py) from the repository root with Python 3.10 or newer. It uses only the standard library.

```sh
python calculations/eight_moments.py
```

The script prints the moments as exact fractions. The first difference appears at order nine for this pair.

## What the detector sees

![A three-site ring with a reversible side state H at site 2. A path reaches net displacement +3 after a visit to H and one backward step.](docs/figures/turn.png)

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

[![Left panel shows the gap between the true affinity and the lower bound shrinking as more moments are matched. Right panel shows higher-cost models separating from the original near the tail edge.](docs/figures/cost.png)](source/figures/cost.pdf)

**Left** — The sharp lower bound approaches the original cost rapidly. **Right** — The warm curves match 2, 6 or 16 moments of the original ring. They separate near the edge of the moment generating function $M(t)=\mathbb E[e^{t\tau}]$. Every step to the right on the horizontal axis divides the distance to the edge by ten.

## What finally distinguishes the two motors?

**No single finite competitor at a different cost can match all the moments at once.** The difference becomes visible when we give very long turns more weight. Section 5 identifies the cost from the value of $M$ at its convergence boundary.

$$
\lambda=\sup\{t:M(t)<\infty\},\qquad A=2\log M(\lambda).
$$

Both example motors have $\lambda=4$. The first gives $M(4)=27$ and the second gives $M(4)=729$. Since $729=27^2$, the second motor produces exactly twice the entropy. [Figure 1](source/figures/cost.pdf) · [Exact checks](calculations/certify.py)

The distinction matters for experiments. Measuring the entire law is an idealization. An independent bound on hidden states gives a second way to identify the cost.

Suppose the ring has at most $m\ge 3$ sites and at most $d$ reversible side states **in total**. One query gives one exact population quantity, such as the next moment of $\tau$, a Laplace value $\phi(s)=\mathbb E[e^{-s\tau}]$, or the next derivative at a previously queried rate. The next query can depend deterministically on earlier answers.

| What is known in advance | Minimum queries in the worst case | Example with $m=3$ |
| --- | ---: | --- |
| No side states | $m+1$ | 4 queries |
| At most $d\ge 1$ side states | $m+2d+2$ | 7 queries for $d=1$ |
| No bound on side states | No finite number suffices | Even fixing the length and tail decay rate leaves the cost unbounded above |

Theorem 2 gives this threshold. With just one allowed side state, [two four-state networks](calculations/budget.py) have **the same first six moments** but affinities of approximately 13.80546 and 16.59623. Their seventh moments differ. Appendix A works out this pair. Sections 9–10 prove the lower bound for arbitrary deterministic adaptive protocols.

If all queries must be fixed before any answer, the [new proof draft](research/Fixed-Queries.pdf) gives **eight** for $m=3,d=1$, compared with seven adaptive queries. It uses the signs of the surviving spectral residues and revisits the seven-entry collision. The [placement argument](research/Multiple-Collisions.pdf) lowers the general upper bound to $\min(2m+4d-2\lceil d/m\rceil,m+6d+1)$. For $m\ge 2d+1$ the new lower bound is $m+4d+1$.

If one site carries all but at most $j$ side states and $3\le m\le 2(d-2j)+1$, the proposed sharp answer is **$2m+2d+2j$**. For example, with five sites and ten side states at one of them, the answer is 30 fixed versus 27 adaptive queries. The proof drafts await independent review.

## What can a finite experiment establish?

Seven queries here mean seven exact population statistics. A detector that observes seven turns has seven random samples. Sections 17–20 give lower confidence limits that remain valid as more independent turns arrive.

In [Figure 2](source/figures/sampling.pdf), we simulated the three-site motor. The exact mean and variance alone give a lower bound of **4.8** without a size constraint. Using the recorded durations, the median lower confidence limit first exceeded 4.8 at **32,768 turns** on the plotted grid. At that point, 188 of 256 simulated streams exceeded the benchmark. This crossing depends on the motor and the observation scheme. [Simulation design and data](calculations/data/README.md)

## What one forward turn can identify

The [network examples](research/Forward-Turns.pdf) include a pair with equal stationary single-turn laws but different affinities. Their two-turn total variances differ by $14/75$. The note also gives a proposed fixed-list lower bound for the original ring model. The [companion](supplement/README.md) now distinguishes finite and infinite support in the proof of Proposition E. The main paper is unchanged. The [detector study](experiments/README.md) separates data analysis from simulations.

With at most $q$ landing phases and a freely chosen fixed start, the [consecutive-turn result](research/Landing-Phases.pdf) gives a sharp length of $2q-1$. The [period calculation](research/Stationary-Turns.pdf) gives the sharp count also for unequal bounds, for example 14 turns for 6 and 10 landings.

For stationary starts by turn index, let $p$ be the greatest common divisor of all closed-walk counts. If $p=1$ is known, the exact law of a single turn determines the affinity. A known upper bound $q$ on the number of landing states gives $\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q$ for $q\ge2$. [Two landings already require two turns](research/Two-Landings.pdf). A four-phase and a thirteen-phase model have exactly the same one-turn law while their affinities differ by $\frac12\log(441/440)$.

The [half-window lower bound](research/Independent-Half.pdf) holds even with prescribed periods $p\ge r$, where $p\ge2$, and a single landing per residue. One network has independent, identically distributed durations through the first $\lfloor p/2\rfloor$ turns. The other has this same law of independent draws indefinitely. Their affinities differ by $\log(441/440)/p$. This also works at equal periods.

For the specific test of the affinity inferred from a renewal model, **pairwise independence through $\lfloor q/2\rfloor+1$ turns suffices** and the length is sharp. For nonconsecutive observations the note gives the exact condition on the sampled lags. With $q=200$, just 20 selected positions among the first 101 suffice for this test.

There is also an [exact half-window theorem on an affine line](research/Affine-Line.pdf). Assume one landing per residue in both models. If the conditional one-turn laws in **one** model span an affine line or a point, the exact threshold is $\lfloor\max(p,r)/2\rfloor+1$ for each prescribed pair $p,r$. This many turns determine the frequencies of the conditional laws as well as the affinity, with no genericity condition.

With one landing per residue, the [same sufficient length](research/Four-Laws.pdf) covers any combined alphabet of **at most four conditional laws**. More generally, the frequency of each law and hence the affinity are determined whenever the number of distinct laws is at most one above their linear rank. There is no restriction on how the two periods are related.

With one landing per residue and at most **five conditional laws in the union**, the half-window identifies the affinity at [equal periods](research/Five-Conditional-Laws.pdf). At [unequal periods](research/Unequal-Five-Laws.pdf) this holds if either is prime, if the larger is twice an odd prime, or if one period is a prime power coprime to the other and its list contains the whole alphabet.

The [adjacency graph draft](research/Five-Law-Graphs.pdf) covers every pair through a larger period of 15. In particular eight successive turns suffice at periods 15 and 10. For arbitrarily large coprime periods it also recovers the original frequencies if every law has at least two possible successors, or every law has at least two possible predecessors, across the two lists.

[Five conditional laws beyond adjacency](research/Beyond-Adjacency.pdf) extends the sharp half-window result to **every pair through a larger period of 19**, without assuming equal second moments at the same hidden position. It also gives tests for gaps in a star and for a scalar projection differing from a common periodic pattern at one site in each list. These tests apply at unbounded lengths under the hypotheses in Sections 3–5 and 10–11. At larger period 20 the isolated-pair case is excluded, leaving the star. The [exact computations](research/five/README.md) cover the graph classifications and bounded searches. The drafts await independent review. The general five-law comparison at unequal periods remains open.

[Periodic markers](research/Periodic-Markers.pdf) extend frequency recovery to any number of conditional laws if there is one landing per residue and the **smaller period is at most the observation length** $\lfloor\max(p,r)/2\rfloor+1$. At this length any remaining frequency discrepancy must involve at least four distinct laws. If the second moments differ, the lists agree outside one variable plane or two variable lines after grouping positions modulo a common divisor.

In the [two-line reduction](research/Two-Class-Reduction.pdf) the two remaining coordinates satisfy two common bilinear relations after further grouping. At least one relation has zero product, which restricts the arrangement of the variable positions even when the lines differ.

When the second moments differ, the two lines **cannot coincide**. The [five-law exclusion](research/Five-Active-Laws.pdf) reduces this case to four possible pairs. Their frequencies are then [determined even with one missing combination of endpoint tests](research/Paired-Axes.pdf). More generally the laws with unequal frequencies cannot all lie on a single affine line in this case.

For $q\ge5$ a [shorter stationary window](research/Shorter-Windows.pdf) gives $\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-1$. With at most four landings, three turns leave at most two possible affinities. Any ambiguity requires two period-four models, each with equal sums of the even and odd conditional means and at least two distinct atoms in the landing spectral measures.

For $q\ge81$, [a uniform bound with two turns omitted](research/Uniform-Omissions.pdf) gives **$\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-2$** for all positive rates in this class, with no bound on the total phase count. The proof includes unequal periods and mixed residues. If both periods equal $q$, [the same window](research/Two-Omissions.pdf) also determines the multiset of the conditional one-turn laws.

For **all rates and periods**, the joint law of $q-D$ stationary turns suffices when $D\ge1$ and $q\ge44D$. The proof combines [two rotated grids](research/Two-Grids.pdf) for equal periods with [one interval of changes](research/Localized-Periods.pdf) for unequal periods. Together with the preceding result this gives

$$
\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-\max\{2,\lfloor q/44\rfloor\}\qquad(q\ge81).
$$

The improvement over the two-turn saving starts at $q=132$. With 2,048 landings the bounds are 1,025 and 2,002 turns. The optimal length remains open. These research drafts await independent review.

For **unequal periods** the condition can be weakened to $q\ge38D$. The two period lengths differ by $e$. If each full period is needed to describe its continued labels, agreement forces each list to repeat at step $e$ outside a single interval of at most $D+1$ positions. One test supported near this interval recovers the mean of any short total-time transform on the repeating part. This sharpens the [earlier comparison](research/Unequal-Periods.pdf) and the [first uniform fraction](research/Uniform-Fraction.pdf).

For **a common period** the proof uses a [Fourier comparison for mixed landings](research/Mixed-Frequencies.pdf). With a single harmonic on the full label circle, $\lfloor q/2\rfloor+3$ turns distinguish different phases up to rotation. At most $q-p+4$ lengths of total-time probes are required after the label readings. An [earlier argument for one landing per residue](research/Equal-Periods.pdf) uses tensor decompositions.

For a third moment involving a repeated position, the [active class argument](research/Active-Class.pdf) localizes the discrepancy. On the resulting [graph of discrepancies](research/Third-Graphs.pdf), agreement of products on at most five distinct positions extends to every subset. This also determines the multiset of labels in that case.

For [four landings](research/Four-Landings.pdf), **three stationary turns suffice when the model has at most 133 phases**, even against a larger competitor with at most four landings. An ambiguity would require both models to have at least 134 phases and at least 14 distinct energies carrying landing atoms in both. The proof includes an [exhaustive integer calculation](research/check_four_landings.py).

For every fixed jump chain and $q\ge4$, [half the bound plus one](research/Generic-Windows.pdf) gives a generic result. Outside a proper algebraic set in the holding means of the recurrent landings, $\lfloor q/2\rfloor+1$ turns suffice against every competitor with at most $q$ landings. At periods $q$ and $q-1$, the generic bound drops to three. The length $\lfloor q/2\rfloor+1$ suffices without exceptions if either model has period at most $\lfloor q/2\rfloor$. The worst case for general rates remains open.

With two independent families of conditional transforms in the first model, [six stationary turns suffice whenever $p>q/2$](research/Residue-Blocks.pdf), regardless of the competing period. Independence holds generically on each fixed jump chain. When $p\ge13$ and $q\ge2p$ the worst-case window under this independence condition is exactly $p\lfloor q/(2p)\rfloor+1$. [Finite networks with differing affinities](research/Sparse-Splits.pdf) attain the lower bound.

The [five-turn refinement](research/Five-Turns.pdf) lowers six to five whenever $p>3q/5$ under the same independence condition. Under the stronger phase separation on page 2, also generic, five suffice throughout $p>q/2$. For example, five suffice at $q=100,p=51$ outside the exceptional set.

For [at most three landings](research/Three-Landings.pdf), the joint law of two successive turns identifies the affinity if their order can be exchanged without changing that law. In the asymmetric case there are at most two possible values. For every fixed jump chain with the other holding means fixed, the two-turn law identifies the affinity outside the zero set of a nonzero polynomial of degree at most four in the landing holding means. This allows competitors with different graphs. The worst-case choice between two and three turns remains open. These claims concern unit crossings and exact population laws in the single-affinity class. The new proof draft awaits independent review.

With at most $n$ states in total, [a finite observation list](research/Finite-Network-Queries.pdf) suffices even with an arbitrary fixed start. Measure the first $2q(2n-q)$ moments of each of the first $2q-1$ cumulative times. For $n=8,q=2$ this needs 56 moments each of the times to records one, two and three. The number of scalar entries grows linearly with $n$ for fixed $q$.

The [research notes](research/README.md) are separate drafts for review. Run `python verify.py --full` for the finite checks and `python verify.py --lean` for the Lean checks, including the supplementary lemmas.

## Reproduce the results

| Goal | Command from the repository root | What to look for |
| --- | --- | --- |
| Compare the two motors | `python calculations/eight_moments.py` | Equal first eight moments, unequal ninth moments, critical values 27 and 729 |
| Bracket the sharp endpoints | `python calculations/certify.py` | Both bounds in the row `p= 8` round to 6.591671 |
| Check the paper and stored tables | `python checks/reproduce.py` | Polynomial identities and all 32 simulation summaries |
| Rerun the study in temporary storage | `python verify.py --full` | Both figures regenerated and six CSV files compared with their originals |
| Replay the formal proofs | `python lean/check.py --fetch` | [Build, axiom audit and kernel checks](lean/checks.txt) |

The first two commands use the Python standard library. For the paper checks and complete study, use Python 3.12 with assertions enabled and install the dependencies with `python -m pip install -r requirements.txt`. The Lean check uses [its own toolchain](lean/README.md#reproduce). The [manual workflow](.github/workflows/verify.yml) lists the same checks for Linux.

<details>
<summary>Regenerate the figures, all four data tables and the paper</summary>

```sh
python -m pip install -r requirements.txt
python calculations/reproduce.py
python calculations/data/export_tables.py
python checks/reproduce.py
```

The full study reproduces the two manuscript figures and prints the [reference output](checks/verification.txt). The export script overwrites the four CSV tables. All examples are synthetic. See the [worked examples](calculations/README.md#work-with-your-own-population-inputs) and [confidence procedures](calculations/README.md#sequential-inference-and-class-exclusion).

Run `python source/build.py` to build the [manuscript source](source/main.tex) with the supplied figures and embedded bibliography. The `accsupp` package preserves overbars when copying the two-model identities from a compatible PDF reader. Run `python docs/figures.py` to regenerate the README graphics.

</details>

### What Lean verifies

[Eight Lean modules](lean/README.md#scope-of-each-proof) cover selected results. They include the exact agreement through derivative eight and separation at nine, a [four-state reversible path](lean/ForwardDissipation/Chain.lean) at each ring site realizing the same transform as the four-leaf example, and the degree argument behind the hidden-state lower bound. The stochastic derivation of the transforms and the optimal adaptive query count still rely on the mathematical proofs in the paper.

## Reading guide

| Question | Sections | Computation |
| --- | --- | --- |
| Which costs fit a finite list? | 2, 5–7 | [Sharp endpoint and realization](calculations/cost.py) |
| How do hidden states change reconstruction? | 3, 8–11, Appendix A | [Exact ambiguity](calculations/budget.py) |
| Which sequences of clock rates recover the cost? | 12–13 | [Clock designs](calculations/clocks.py) |
| What can the full distribution and its tail identify? | 4, 14–15, 21 | [Mixtures and hidden costs](calculations/verify_extensions.py) |
| How do side excursions change the fluctuation bounds? | 16 | [Cumulants](calculations/fluctuations.py) |
| What can a finite sample establish? | 17–20 | [Timing observations](calculations/certify_clock.py) · [Pulse counts](calculations/pulse.py) |

### Companion research note

[**One bit per turn for forward dissipation**](supplement/Forward-Dissipation-Companion.pdf) · [Assumptions and reproducible examples](supplement/README.md)

The companion note asks what a detector can recover if it retains only one bit per turn or groups all counts above a cap. The near-stall risk results assume bounded network size and rates and a fixed number of completed turns.

### Related work

The bare-ring threshold for $3\le n\le m$ is due to [EDGE-Public 478, Theorems L1–L2](https://github.com/LUOLINGc325/EDGE-Public/blob/e8c8bff0bca32ec571aef5a1fe9fbc52a1880491/papers/unicyclic-passage-inverse-geometry/paper.md?plain=1#L990-L1082). Section 16 compares with [Li and Yeroushalmi's bare-ring fluctuation bounds](https://github.com/brandonlign/first-passage/blob/2969fc12c4dd505bc0089cf03a950e9d5b83ce81/paper/main.tex#L251-L280). Related inverse problems include [inference from a resolved transition pair](https://github.com/cct1123/markov-thermodynamic-identifiability/blob/710b992dc8b34c449e994a37bf899f3af149a8db/manuscript/main.tex#L287-L299) and [hidden Markov realizations](https://arxiv.org/abs/2609.14623).

## Use of large language models (LLMs)

OpenAI Codex also assisted with the 17 December research note, computational checks, Lean extensions and release documentation.

OpenAI GPT (Astra) assisted with mathematical derivations, proof checks, literature searches, code for calculations and plots, and writing. OpenAI Codex assisted with exposition, the side-state bounds in Section 14, algebra checks, reproduction and typesetting. In the companion note it also assisted with Proposition E and the nonuniform ring example.

## Citation and license

Jiangjie Qiu, Yaotian Yang and Honghao Chen (2026). *When forward cycle times determine dissipation*. [Zenodo · version 2](https://doi.org/10.5281/zenodo.25242186) · [BibTeX](docs/citation.bib) · [Citation metadata](CITATION.cff).

The [current PDF](Forward-Dissipation.pdf) is byte-identical to the main file in the second deposit. Use the [concept DOI](https://doi.org/10.5281/zenodo.25220875) for the work across deposits and the Git commit for the source, data and Lean proofs.

The [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/) covers the main PDF only. The code, data and companion note are outside this grant.

## Other papers in this project

[AB-Annihilation](https://github.com/sunyrain/AB-Annihilation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
