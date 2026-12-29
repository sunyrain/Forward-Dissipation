# Research notes

**29 December 2026 · [Two gaps with three states and forward rank at most two](2026-12-29/rank-two/Two-Gaps-at-Rank-Two.pdf)** · [中文导读与复算](2026-12-29/rank-two/README.md)

With exact times, at most three states and actual forward rank at most two, the working proof covers homogeneous limits and the decoupling equality. The full three-state case with rank increases remains open. [A separate correction](2026-12-29/rank-two/Elimination-Correction.pdf) replaces the matrix elimination in Sections 7 and 8 of the 28 December decoupling candidate. Both supplements are by Jiangjie Qiu and await independent review.

[中文审读与待解问题](Review.zh-CN.md) · [Verification record](verification/README.md)

## Adjacent gaps and two hidden states · 28 December 2026

**[Two hidden states and sparse passages](2026-12-28/two-state/Sparse-Two-State.pdf)** · [中文导读和复算](2026-12-28/two-state/README.md)

For exact timing with at most two states, 15 adjacent-gap transforms give squared risk at most $C/(nr^2)$ on the full compact class. With locally constant forward rank and count period, 15 single-gap transforms suffice for $C/(nr)$. A matching lower bound holds on classes containing the specified homogeneous paths. The general joint optimum in precision and retention remains open.

**[A rank change limits precision](2026-12-28/rank-change/Sparse-Jumps.pdf)** · [中文导读及两组检验](2026-12-28/rank-change/README.md)

The uniform $C/(nr)$ bound fails even for families of strictly positive two-state networks of count period one with known mean gap and unknown retention. On two explicit curves the minimax squared risk is of order $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$ for a stationary sequence. Independent restarts from the same marginal replace the last term by $(nr^3)^{-1}$. Together with the preceding upper bound this gives the optimal order $1/(nr^2)$ for $n\ge r^{-3}$ on any stated two-state envelope containing those curves.

**[Stable recovery through a change of count period](2026-12-28/period-change/Period-Change.pdf)** · [中文导读及复算](2026-12-28/period-change/README.md)

A change of count period alone preserves the uniform $C/(nr)$ squared risk bound on the stated two-state families. Local constancy of the forward rank suffices. The proof allows comparisons across periods and across ranks separated in the compact family. It uses fifteen one-gap Laplace values or a 1025-point integer grid with exact timing.

**[Sharp recovery near a loss of forward rank](2026-12-28/rank-contact/Rank-Contact.pdf)** · [中文导读及复算](2026-12-28/rank-contact/README.md)

The one-gap inverse is uniformly $1/2$-Hölder on the stated two-state compact families allowing changes of both rank and period. The theorem excludes rank-one two-state limits with both counted row sums constant across states. With exact consecutive gaps, the combined squared risk is at most $C\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$. This order is sharp on these families when they contain the two curves of the rank-change example. Independent mathematical review is pending.

**[Uniform recovery at a decoupled two-state limit](2026-12-28/decoupled/Decoupling.pdf)** · [中文导读及复算](2026-12-28/decoupled/README.md)

This adds the previously excluded two-state limits. On the full envelope of Theorem 3 with its stated margins, exact consecutive gaps have minimax squared risk of order $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$. For independent draws from the stationary marginal the order is $\min\{1,(nr)^{-1/2}\}$. At a decoupled point, the local transition occurs when $(O_{12}+O_{21})/\mathrm{tr}(U)=2/\sqrt v$. Boundary cases are listed separately. Independent mathematical review is pending.

**[A two-thirds recovery law for two locally regular families](2026-12-28/mixed/Mixed-Limits.pdf)** · [中文导读及复算](2026-12-28/mixed/README.md)

The two specified neighborhoods each have a Lipschitz one-gap inverse. Their union has optimal exponent $2/3$. With exact timing the corresponding squared risks on the union have orders $\min\{1,(nr)^{-2/3},(nr^2)^{-1}\}$ for a consecutive record and $\min\{1,(nr)^{-2/3}\}$ for independent stationary draws. The working draft includes explicit paths and full-record comparisons.

**[Short blocks for a finite hidden counter](2026-12-28/cycles/Period-Blocks.pdf)** · [中文导读及复算](2026-12-28/cycles/README.md)

For arbitrary hidden size, the count periods can control the required block length. Periods bounded by $D$ including limits give a sufficient length $2D$ with unknown retention and $2D-1$ with calibration. A fixed period $d$ gives $d+1$ and $d$ respectively, or $d$ for both if the forward matrix has rank $d$. The proof also treats families with several locally constant periods and gives finite designs and risk bounds.

**[Observation length across changing periods](2026-12-28/general-periods/General-Periods.pdf)** · [中文导读与复算](2026-12-28/general-periods/README.md)

With unknown retention, a block of $M$ consecutive gaps suffices on compact families of at most $M$ states whose forward matrices remain invertible. With arbitrary ranks, $2M-2$ suffices for $M\ge4$. The estimates are Lipschitz on the specified rate envelope. Four further working drafts separate the following settings.

- [Two gaps near generic driven rings](2026-12-28/rings/Two-Gaps.pdf) cover every fixed size and allow the period to drop to one.
- [Three gaps across rank and period changes](2026-12-28/three-gaps/Three-Gaps.pdf) suffice under a pair of span tests. These hold generically for every strongly connected support made of forward and zero-count edges with at least one forward edge.
- [Extra states in few phases](2026-12-28/localization/Phase-Localization.pdf) give lengths independent of the total period under the stated localization and unequal-rate conditions.
- [Phase windows at an aggregated base](2026-12-28/phase-windows/Phase-Windows.pdf) give a logarithmic dependence on period for fixed alphabet size and a primitive list of phase rates.

Each folder contains the source, a Chinese guide and a reproducible check. The lengths are sufficient bounds. Independent mathematical review is pending.

**[Adaptive records and critical two-state laws](2026-12-28/embedding/Critical-Embedding.pdf)** · [中文导读与复算](2026-12-28/embedding/README.md)

For the critical family with at most $N$ readings and $A$ adjacent pairs, the squared minimax risk has order $\min\{1,(Nr)^{-1/2},(Ar^2)^{-1}\}$ for a fixed schedule. Adaptive placement replaces the last term by $[r\min\{A,Nr\}]^{-1}$. Exact embeddings transfer the lower bounds to larger neighborhoods. Matching upper bounds apply to the stated small family and its images.

**[An unknown coarse clock](2026-12-28/calibration/Unknown-Clock.pdf)** · [中文导读与复算](2026-12-28/calibration/README.md)

For one physical state with independent Gaussian duration errors of fixed positive scale, unknown bias and variance, unknown mean and retention, and no calibration sample, order $r^{-8}$ readings are needed for a small fixed affinity error. Knowing the true mean reduces this to $r^{-6}$. The paper also treats finite reference samples and hard calibration budgets. The results concern individual durations and allow negative readings. Independent mathematical review is pending.

**[Spectral reflection with an unknown Gaussian clock](2026-12-28/spectral-clock/Clock-Reflection.pdf)** · [中文导读与复算](2026-12-28/spectral-clock/README.md)

Independent Gaussian duration errors with unknown offset and variance admit a calibration-free design using blocks through length $2M-1$. The paper gives a polynomial upper bound in the ratio of clock width to $r$. At width comparable to $r$, two consecutive durations in the full two-state class give squared risk at most $C\min\{1,(nr^2)^{-1}\}$. The assumptions include one affinity, compact rate, drift and cut bounds, and signed readings. The general powers are sufficient bounds.

**[A hidden time offset at a nilpotent forward rate](2026-12-28/hidden-offset/Hidden-Offset.pdf)** · [中文导读与复算](2026-12-28/hidden-offset/README.md)

For the full compact two-state class, 4866 distinct positive frequencies of one measured gap yield a uniform half-Hölder inverse, including zero direct first-passage coefficient. Near a balanced nilpotent point an unknown offset cancels a physical first variation. With signed Gaussian readings at fixed positive scaled variance, the local adaptive information from $A$ adjacent pairs among $N$ readings has order $r\min\{Nr,A[1+\log_+(Nr/A)]\}$ for $A>0$. The matching lower bound includes optional offset calibration. When the variance is fixed at zero the endpoint changes the rate.

**[Vanishing timing scatter on a fixed schedule](2026-12-28/vanishing-scatter/Vanishing-Scatter.pdf)** · [中文导读与复算](2026-12-28/vanishing-scatter/README.md)

Near the two-state nilpotent point, put $\delta=\min(1,(Nr)^{-1/2})$. Without calibration the independent-draw risk is of order $\delta^2+\delta\sigma$ for known Gaussian scatter $\sigma$, and $\delta^2+\min(\delta,\delta^{2/3}\sigma^{4/3})$ for an unknown scatter bounded by $\sigma$. The full fixed-schedule rate includes consecutive readings, a single omission and both reference channels. Longer separations do not improve the order.

**[Adaptive precision with a hard budget for pairs](2026-12-28/adaptive-precision/Adaptive-Precision.pdf)** · [中文导读与复算](2026-12-28/adaptive-precision/README.md)

In the local two-state experiment, both scatter and the budget for adjacent readings may shrink relative to the available record. The minimax rate accounts for how a selected reading changes the distribution of its follower. For example, with $q=r$, $N\asymp r^{-13}$ and $A\asymp r^{-8}$ without calibration, adaptive and fixed squared risks have orders $r^9/\log^2(e/r)$ and $r^6/\log^2(e/r)$ respectively. The adaptive order also holds without external randomness or with only expected budgets. Independent mathematical review remains pending.

**[Two gaps near every positive three-state ring](2026-12-28/three-rings/Three-Rings.pdf)** · [中文导读与复算](2026-12-28/three-rings/README.md)

For any compact set of positive three-state rings together with count-period-one reference models, two consecutive gaps suffice for a uniform Lipschitz estimate on a relative neighborhood. This includes homogeneous rings and perturbations breaking the count period. With at most three states, 27 suitable ordered frequency pairs give squared risk at most $C\min\{1,1/(nr^2)\}$ for the normalized target from one exact record. Period-two limiting networks with three states remain outside this theorem.

**[A sufficient length of $2M-3$](2026-12-28/one-fewer/One-Fewer.pdf)** · [中文与复算](2026-12-28/one-fewer/README.md) · **[Two gaps near the nilpotent period-two models](2026-12-28/nilpotent-pairs/Nilpotent-Pairs.pdf)** · [中文与复算](2026-12-28/nilpotent-pairs/README.md)

For $M\ge3$ and exact timing, the full compact envelope with at most $M$ states admits a Lipschitz inverse for the normalized target from words of length $2M-3$, including changes of rank and count period. At three states, two consecutive gaps already suffice near compact sets combining count period one, the three-rings and the period-two models with nilpotent forward matrix. The period-two case with a forward cycle remains outside the latter result. Both bounds are sufficient lengths under the stated measurement rules.

**[Two gaps near coupled two-phase counters](2026-12-28/two-phases/Two-Phases.pdf)** · [中文与复算](2026-12-28/two-phases/README.md)

The preceding two-gap result extends to three-state count-period-two references with a forward cycle when the kernel line is coupled. Two explicit, inequivalent rate matrices have the same joint law of every retained gap sequence and the same base dissipation $(8/17)\log 2$. This result leaves fully decoupled limits and mixed comparisons with true two-state period-two models to a separate analysis.

**[Two gaps at decoupled limits](2026-12-28/collapsed/Collapsed-Phases.pdf)** · [中文与复算](2026-12-28/collapsed/README.md)

Read the [correction to Sections 7 and 8](2026-12-29/rank-two/Elimination-Correction.pdf) with this version. A candidate extension for independent review adds decoupled three-state period-two limits and true two-state period-two references with $ad\ne b\beta$. It allows changes of rank nearby. The two-gap result on this mixed class does not cover all decoupled limits. The algebra checks leave the analytic order comparisons for review.

## Retained passages and sample complexity · 28 December 2026

[Overview and reproduction · 中文](2026-12-28/README.md) · [Programmable offsets](2026-12-28/OFFSETS.md) · [Lipschitz recovery](2026-12-28/STABILITY.md)

The [timing analysis](2026-12-28/Timing-Resolution.pdf) includes finite tests on the same pair of one-state networks. The [finite design](2026-12-28/Finite-Networks.pdf) and its [stability refinement](2026-12-28/Lipschitz-Recovery.pdf) allow unknown retention and varying hidden networks on compact classes. These single-author notes are for mathematical review.

## Independently missed events

[What one forward turn can identify · v3](Forward-Turns.pdf) · [TeX](Forward-Turns.tex) · [One-law calculations](one-law/README.md) · [Earlier checks](retention/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25628940)

Pages 14–18 recover independent retention and affinity from one visible gap law in networks of at most two states. Pages 19–26 give finite observation bounds, an explicit 15-node list and two exact inversions using only the first 31 moments. Pages 27–29 treat two classes without a state bound. Page 30 shows why exact identification can coexist with large numerical sensitivity. These preprint arguments await independent review.

Pages 6–10 identify the retention probability from the first two observed total-time laws with no state-count bound. Period information then gives a sufficient number of laws for recovering affinity. Pages 11–13 use short-gap correlations in the more restrictive deterministic cycle model and give a finite-record bound. The unthinned period argument below predates this extension.

## The period of a current and the starting law

[20 December 2026 draft](Stationary-Turns.pdf) · [TeX](Stationary-Turns.tex) · [Exact checks](check_stationary.py) · [Numerical continuation](continue_stationary.py) · [Lean](StationaryTurns.lean)

In the single-affinity class with unit crossings, let $p$ be the gcd of closed-walk counts. With stationary starts by turn index and $p\le b$, the first $b$ cumulative-time laws suffice. Any single cumulative law at a known positive multiple of $p$ also suffices. In particular one turn suffices for $p=1$. When the number of landing states is at most $q\ge3$, examples on $q,q-1$ landings agree for $\lfloor q/2\rfloor$ turns as joint laws. The exact general stationary length is still open.

For arbitrary fixed starts and individual landing bounds $u,v$, the draft gives the sharp count. Set $a=u-p,b=v-r$. Then

$$
N(u,v)=\max_{1\le p\le u,\ 1\le r\le v}\left[p+r-\gcd(p,r)+\min(a,b)+\mathbf{1}_{a\ne b}\right].
$$

The upper bound uses the laws of sums over consecutive subintervals. The examples agree as joint laws until the last turn required. This settles the unequal bounds left by [the earlier note](Landing-Phases.pdf), including pairs where the recurrence bound is too large. For instance $N(6,10)=14$ and $N(10,15)=23$.

Run `python -B research/check_stationary.py` and `python -B research/continue_stationary.py` from the root. The first script checks 4,096 pairs of bounds, 80,565 matrix entries in first-step equations, 32 stationary windows and full-rank examples. The second tracks a matrix root twice around its first spectral edge at 65 digits for periods one through three. The latter test is numerical. Run `lake env lean -DwarningAsError=true ../research/StationaryTurns.lean` from `lean/` for 14 lemmas covering algebra, the periodic comparison and the stationary bound assuming the branch formula. The spectral and probabilistic arguments are on paper. OpenAI Codex assisted with this draft and its checks. Independent mathematical review is pending.

## Independent durations on selected turns

[20 December 2026 draft](Independent-Half.pdf) · [TeX](Independent-Half.tex) · [Exact checks and rate generator](check_independent_half.py) · [Lean](IndependentHalf.lean)

The first $\lfloor p/2\rfloor$ durations can be independent and identically distributed while concealing an affinity error of $\log(441/440)/p$. This holds for **any prescribed periods $p\ge2$ and $r\ge1$**. The first model has one landing per residue. The second has the same law of independent draws for the entire stationary sequence, also with one landing per residue. At most $15p$ and $6r$ phases are needed. In particular one may take $p=r$ or $r=1$. Adding one more turn already separates the variances of the total time.

Let $S$ be a nonempty set of selected turn indices. At period $p$, pairwise independence on $S$ guarantees $A=\log\widehat H(0)$ for all models exactly when two distinct indices agree modulo $p$ or $S-S$ covers all residues modulo $p$. Here $H$ is the one-turn transform and the hat denotes its second branch. If this fails, even joint independence on $S$ is insufficient. With only a landing bound $q$, require the criterion for every $p\le q$. The sharp consecutive length for this implication is $\lfloor q/2\rfloor+1$. Within that window any selection realizing every positive lag up to $\lfloor q/2\rfloor$ also suffices. The note includes a lower bound on the affinity using small continued correlations.

The construction extends [the two-landing example](Two-Landings.pdf). Four types of link realize an arbitrary separation of the two altered positions. Matching the responses at both ends preserves the passage laws even across backward excursions. Run `python -B research/check_independent_half.py` for an exact certificate at 14 poles, 4,082 selections, 3,183 hidden joint laws, 685,880 consecutive window positions and 15 independent checks of the raw jump equations at 90 digits. Add `--rates 4` for the rate pairs of the period-four model, or choose any integer period at least two. From `lean/` run `lake env lean -DwarningAsError=true ../research/IndependentHalf.lean` for 37 lemmas, including the finite correlation criterion, the half-window threshold, product cancellation and boundary identities. OpenAI Codex assisted with the construction and checks. The stochastic proof is on paper and awaits independent review.

## A sharp threshold on an affine line

[20 December 2026 draft](Affine-Line.pdf) · [TeX](Affine-Line.tex) · [Exact checks](check_affine_line.py) · [Lean](AffineLine.lean)

Suppose there is one landing per residue in both networks. If the conditional one-turn laws in just one network lie on an affine line (including a point), the first $\lfloor\max(p,r)/2\rfloor+1$ consecutive durations **determine the frequency of each conditional law** and hence the affinity, at arbitrary periods $p,r$. This length is sharp for every pair of periods by [Independent durations on selected turns](Independent-Half.pdf). At equal periods, tests on at most three positions within the window suffice.

The two rightmost poles of the products with the second branch give a structural constraint. In linear dimension $d+1$ either the conditional transforms lie in a union of four proper subspaces or they take at most $2^d$ values. On a common affine line there are at most four. Four distinct values force two disjoint pairs to alternate in both networks. In this last case the joint law at any $k$ selected turns suffices if $2^k>((p+r)/2)^2$. The argument uses a tensor support bound. The remaining small unequal periods admit an arithmetic proof using an odd prime.

Run `python -B research/check_affine_line.py` for 18,596 exact four-label candidates, 5,256 three-label correlation rows, 13,296 sparse tensor checks and 25 finite-field quotient dimensions. From `lean/` run `lake env lean -DwarningAsError=true ../research/AffineLine.lean` for 30 lemmas including the tensor support bound, variance comparison and modular elimination. OpenAI Codex assisted in the derivations and checks. The analytic reduction and the full theorems are on paper and await independent review.

## Four conditional laws on a plane

[20 December 2026 draft](Four-Laws.pdf) · [TeX](Four-Laws.tex) · [Exact checks](check_four_laws.py) · [Lean](FourLaws.lean)

Consider the combined set of distinct conditional one-turn transforms in two networks with one landing per count residue. Let $d$ be its linear rank. If there are at most $d+1$ different transforms, the first $\lfloor\max(p,r)/2\rfloor+1$ consecutive durations determine all their frequencies and hence the affinity. Together with [the result on an affine line](Affine-Line.pdf), this covers **all comparisons with at most four distinct conditional laws**, at arbitrary prescribed periods.

For arbitrary normalized real vectors the result holds if no three are collinear, or if the periods are coprime and $d\ge3$. The difference between the two unobserved second-moment matrices has at most one positive and one negative eigenvalue. When it is nonzero, every test in its kernel has period dividing $\gcd(p,r)$. Tracking the one possible linear dependence reduces the main case to a convex quadrilateral. Reduction modulo a prime either merges two letters or confines all variation to one residue class. A scalar test whose square is linear then lets us compare these classes and shorten the two periods together.

For the network, pages 15–18 handle collinear triples. Count zeros minus poles of each product with the second branch to the right of any real cut. The sum along any consecutive arc has absolute value at most one, by the argument of a ratio of two diagonal resolvents. At most one linear dependence makes this integer count a linear test if the frequencies differ. A quantized variance then rules out the discrepancy.

Run `python -B research/check_four_laws.py` for 47,422 prime-field word tests, 11,618 prime-power calculations, 4,777 binary circles, 73,704 comparisons of incomplete periods, 61,200 marked sets and 16,384 rational ratios with interlacing zeros and poles in each resolvent. From `lean/` run `lake env lean -DwarningAsError=true ../research/FourLaws.lean` for 38 lemmas, including the signed rank bound, off-diagonal elimination, propagation between successive changes and completion of the missing entry. OpenAI Codex assisted with the derivations and checks. The full theorem is a paper proof awaiting independent review.

## Periodic markers in a stationary comparison

[20 December 2026 draft](Periodic-Markers.pdf) · [TeX](Periodic-Markers.tex) · [Exact checks](check_periodic_markers.py) · [Lean](PeriodicMarkers.lean)

Use one landing per count residue and compare $n=\lfloor\max(p,r)/2\rfloor+1$ successive durations. The conditional laws have equal frequencies if $\min(p,r)\le n$, with no limit on how many distinct laws occur. For any periods a nonzero difference of frequencies must involve at least four laws. In particular three collinear laws cannot account for the discrepancy, regardless of any additional laws on or off their line.

For any normalized vectors, a difference of second moments forces a common divisor of the periods with at most two variable classes of positions. To see this, attach a full rotation of periodic coordinates to each letter. Two additional marker tests can be evaluated along with any observed pair. The signed rank bound then confines variation to at most two rotations on a common sphere. Repeating the construction aligns all the fixed classes. For passage laws the remaining cases with unequal second moments reduce to one plane or two lines. If the two lines coincide, at most five laws occur in their two classes.

Run `python -B research/check_periodic_markers.py` for 664,356 two-marker tests, 7,553 rotation selectors, 1,327 midpoint checks, 6,364 norm quadratics, all 720 orders of six letters and 343,480 variance comparisons. From `lean/` run `lake env lean -DwarningAsError=true ../research/PeriodicMarkers.lean` for 38 lemmas including sphere intersections, variance gaps and the smallest-root calculation. OpenAI Codex assisted with the derivations and checks. The full theorems are paper proofs awaiting independent review.

## Two varying positions in a period

[20 December 2026 draft](Two-Class-Reduction.pdf) · [TeX](Two-Class-Reduction.tex) · [Exact checks](check_two_class.py) · [Lean](TwoClassReduction.lean)

Under the two-line alternative of the marker theorem the second moments have opposite signs of discrepancy. After further grouping, the two remaining coordinates obey common laws $(X_i-a)(Y_i-b)=K$ and $(Y_i-c)(X_{i+1}-d)=L$. At least one of $K,L$ vanishes. The remaining possibilities are isolated deviations from a baseline or alternating entries with restrictions on their neighbors. This holds for general real scalar tests, even for distinct lines.

The script checks 5,714 separations by reconstructing quadratic entries, 323,900 mixed placements, 7,046 divisors, 27,480 retained gaps and 3,816 four-pair words. The 32 Lean statements include signed dimensions, the missing square, degree budgets and the fractional linear relation. The proof of the selection and reduction is in the paper and awaits independent review.

## Five laws in two varying positions

[20 December 2026 draft](Five-Active-Laws.pdf) · [TeX](Five-Active-Laws.tex) · [Exact checks](check_five_active_laws.py) · [Lean](FiveActiveLaws.lean)

Suppose the stationary comparison has unequal second moments and the two variable classes lie on the same affine line. The [two-class reduction](Two-Class-Reduction.pdf) can be taken with exactly four remaining conditional laws. Up to reading the lists in reverse, the only pairs are $(A,C),(A,D),(C,B),(D,B)$. Every pair ending in $B$ has the same predecessor, either $(A,C)$ or $(A,D)$. The [four-letter calculation below](Paired-Axes.pdf) excludes this last pattern using the full comparison.

For five laws, the first three real root levels force two pairings and an alternation. Together the two bilinear relations reduce each sequence to short and long blocks. Four two-position moments of these blocks rule out the only possible change of frequencies.

Run `python -B research/check_five_active_laws.py` for exact root histories, 3,388 paired supports and 16,380 cyclic arrangements of the blocks. From `lean/` run `lake env lean -DwarningAsError=true ../research/FiveActiveLaws.lean` for 24 lemmas, including the change of frequencies and the block moments. OpenAI Codex assisted with the derivations and checks. The full proof awaits independent review.

## Four laws on two axes

[20 December 2026 draft](Paired-Axes.pdf) · [TeX](Paired-Axes.tex) · [Exact checks](check_paired_axes.py) · [Lean](PairedAxes.lean)

For cyclic lists of lengths $P>R>\lfloor P/2\rfloor+1$ taking two nonzero values per axis, affine product tests through $\lfloor P/2\rfloor+1$ slots recover the frequencies even when the combination of the first $X$ and last $Y$ tests is missing. The proof lifts the multiplicity of a projected word modulo prime powers. It also gives a rank increment of at least two when two consecutive lists of product tensors are connected and the letters span a plane.

This eliminates the last case in [Five laws in two varying positions](Five-Active-Laws.pdf). With one landing per count residue and unequal second moments, all laws whose frequencies differ cannot be confined to a single affine line. Equal second moments remain a separate question.

Run `python -B research/check_paired_axes.py` for 1,797 modular expansions, 3,840 rank steps and 6,582,240 comparisons by exact tensor keys. In 38 modular examples the endpoint test detects a discrepancy missed by the shorter tensor. From `lean/` run `lake env lean -DwarningAsError=true ../research/PairedAxes.lean` for 17 lemmas including the distance and endpoint calculations. OpenAI Codex assisted with the derivations and checks. The general proof awaits independent review.

## Five conditional laws at equal periods

[21 December 2026 draft](Five-Conditional-Laws.pdf) · [TeX](Five-Conditional-Laws.tex) · [Exact checks](check_five_conditional.py) · [Lean](FiveConditionalLaws.lean)

For a single landing per residue write $E$ for the union of conditional one-turn transforms and $d$ for their linear rank. If $|E|\le d+2$ and the two hidden same-slot second-moment forms agree, the joint law of $\lfloor\max(p,r)/2\rfloor+1$ consecutive turns determines the distribution of the continued values and hence the affinity. At equal periods the moment equality follows from the observable lags. Together with the affine-line result this covers at most five laws. Original frequencies can remain undecided within a single continued value.

Run `python3 -B research/check_five_conditional.py` to check the context ranks, root transitions and abstract vector examples. The 26 Lean declarations check specific combinatorial and algebraic implications. The spectral argument and assembly of the theorem require mathematical review.

## Five conditional laws at unequal periods

[21 December 2026 draft](Unequal-Five-Laws.pdf) · [TeX](Unequal-Five-Laws.tex) · [Arithmetic](five/check_arithmetic.py) · [Reproduction](five/README.md)

Keep one landing per residue, at most five laws across the two lists, and the same observation length. No assumption on hidden second moments is needed in these families.

| Periods | Conclusion |
| --- | --- |
| Either is prime | All original frequencies and the affinity |
| One is a prime power, coprime to the other, and its list contains the whole alphabet | All original frequencies and the affinity |
| The larger is twice an odd prime | The affinity |
| The larger is at most 14 | The affinity, using finite computations for some pairs |

The prime proof uses a valuation ring to allow real coordinates. For prime powers, binomial differences give a reduced period and tests on repeated phases rule out the surviving multiplicities. For twice an odd prime, adjacent products make the leading terms from the two parities agree. The comparison at 14 and 10 therefore has a proof independent of the enumeration.

## Five conditional laws and the adjacency graph

[21 December 2026 draft](Five-Law-Graphs.pdf) · [TeX](Five-Law-Graphs.tex) · [Graph classification](five/graphs.py) · [Isolated pairs](five/isolated.py) · [Plane test](five/certify.py) · [Reproduction](five/README.md)

At periods **15 and 10**, the exact observation length for the affinity is **eight**. The proof also treats 15 against 9, 12 and 14. The preceding results cover every other shorter period. The lower bound uses only three conditional laws. These claims concern exact stationary observations and a single landing per count residue.

For a length-independent criterion, draw every directed adjacency found in either list. Suppose every law has two distinct successors or more, or every law has two distinct predecessors or more. At coprime periods this recovers all original frequencies. The signed-index conditions in Theorem 2 cover additional noncoprime pairs. Corollary 5 treats the case of no collinear triples and gives a necessary condition involving a consecutive repetition and a constant norm.

The proof uses a finite classification of directed graphs. In the absence of a nonzero periodic adjacent residual, a hypothetical nonzero second-moment difference requires a star or a collinear triple whose two remaining letters never occur consecutively. Appended calculations use exact integer tests with real letter coordinates.

## Five conditional laws beyond adjacency

[21 December 2026 draft](Beyond-Adjacency.pdf) · [TeX](Beyond-Adjacency.tex) · [Phase checks](five/phases.py) · [Larger periods](five/extension.py) · [Aligned words](five/aligned.py) · [Reproduction](five/README.md)

For one landing per count residue and at most five conditional laws in the union, the exact stationary joint law of $\lfloor p/2\rfloor+1$ turns identifies the affinity for **every prescribed pair $2\le p\le19$, $1\le r\le p$**. This is sharp even with only three laws. The result uses eight new finite comparisons, with no equality assumption on hidden second moments.

For arbitrary lengths, a nonzero residual of an adjacent test with period dividing $\gcd(p,r)$ must have least period $h$ with $p/h\ge13$ in the remaining plane comparison. The proof selects the phase using disjoint pairs. In a star with no three letters collinear, two leaves at distance two suffice for identification when $p$ is even, $p-r\ge3$ and the lengths are coprime.

Suppose a scalar projection agrees with the same periodic pattern except at one position of each circle, both exceptions in the same phase. Let $t\mid\gcd(p,r)$ be the least period of the pattern. The lists agree at every observed nonzero offset from the exceptions. If the hidden second moments differ, exactly one phase has a negative variance difference in the complementary coordinate. This case is excluded if no three letters are collinear, or if $p/t\le20$ even with collinear triples. At $p=20$ this rules out the isolated pair for every shorter period, leaving the star. The general comparison remains open. The drafts and computations await independent review.

## How far can we shorten a stationary record of forward turns?

[20 December 2026 draft](Shorter-Windows.pdf) · [TeX](Shorter-Windows.tex) · [Exact checks](check_shorter_windows.py) · [Lean](ShorterWindows.lean)

With at most $q\ge5$ landings, the joint population law of $q-1$ consecutive turns determines the affinity for stationary starts. Together with the preceding examples this gives

$$
\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-1 .
$$

For $q\ge4$ this window always suffices between different periods. The comparison between periods $q$ and $q-1$ allows a mixed residue in the shorter model. Its contribution is an ordered tensor on two adjacent positions. Cyclic correlations reduce the longer list to a line and a shifted difference. If both periods are $q$, the missing product constrains the laws to a line or a convex polygon in a plane. Counting at the largest real pole excludes both for $q\ge5$.

With $q=4$ a three-turn window allows at most **two** affinities. If there is an ambiguity, both models must have period four. In each one the four conditional transforms satisfy $f_0+f_2=f_1+f_3$ and the landing spectral measures must have atoms at two distinct energies. The count of three is sharp when the sums of the even and odd conditional means differ in any period-four model in the class. The unrestricted count is still three or four.

Run `python -B research/check_shorter_windows.py` for 32,730 subset tests, 76 cyclic examples, 9,828 tensor entries, 24 local order profiles, 1,152 trigonometric residues and both branches of 24 passage systems. From `lean/` run `lake env lean -DwarningAsError=true ../research/ShorterWindows.lean` for 19 lemmas. OpenAI Codex assisted with the draft and its checks. The analytic and probabilistic arguments await independent review.

## Omitting two turns in a periodic network

[20 December 2026 draft](Two-Omissions.pdf) · [TeX](Two-Omissions.tex) · [Exact checks](check_two_omissions.py) · [Lean](TwoOmissions.lean)

For two equal periods $p\ge81$ with one landing per residue in each model, the joint law of **$p-2$ stationary turns** determines the multiset of the conditional one-turn laws and hence the affinity. The order of that multiset need not be reconstructed. The proof allows dependent lists of transforms and arbitrary total phase counts. It covers one case of the general window problem.

Equality of the windows gives matching moments through degree $\lfloor(p-1)/2\rfloor$ on a space of transforms. Bounds on the orders of spectral ratios force a linear functional with few values on the support of the signed difference. Fourier interpolation at the roots of two real-rooted polynomials handles the case of alternating values.

Run `python -B research/check_two_omissions.py` for the degree comparisons, 88 cofactor systems, 21,924 interpolation vectors, 30,548 supports, 19,370 relative positions and 4,056 lists with exceptional values. From `lean/` run `lake env lean -DwarningAsError=true ../research/TwoOmissions.lean` for 19 lemmas including the integer refinement in all degrees. OpenAI Codex assisted with the derivation and checks. Independent mathematical review is pending.

## A uniform bound with two turns omitted

[20 December 2026 draft](Uniform-Omissions.pdf) · [TeX](Uniform-Omissions.tex) · [Exact checks](check_uniform_omissions.py) · [Lean](UniformOmissions.lean)

With a common landing bound $q\ge81$, **$q-2$ stationary turns suffice** for every choice of positive rates in the single-affinity class with unit crossings. This uses the exact joint law and places no bound on the total number of phases. For example the minimum length for $q=100$ lies between 51 and 98. The sharp general bound is open.

The previous note handles two full periods. With periods $q-1$ the omitted position differentiates a polynomial with one quadratic factor that records a possible dependence between consecutive durations. For unequal periods we move vacancies between observed blocks. A matrix polynomial of rank one and a comparison of third moments restrict the list of labels. A short product selects one position in each cycle. Differences of total-time transforms then give the affinity comparison.

Run `python -B research/check_uniform_omissions.py` for 1,148 cuts, 230 normalized slopes, 3,413 sets of isolated slots, 27,054 triple placements, 8,978 vacancy configurations, 56 rank tests, 1,625 sparse supports and 3,612 marker products. The 22 Lean lemmas include the odd-period pairing argument from its Gram and support hypotheses, the conjugate pair calculation and the constant norm comparison. Run `lake env lean -DwarningAsError=true ../research/UniformOmissions.lean` from `lean/`. OpenAI Codex assisted with the derivation and checks. The full proof awaits independent review.

## Comparing stationary records of unequal periods

[20 December 2026 draft](Unequal-Periods.pdf) · [TeX](Unequal-Periods.tex) · [Exact checks](check_unequal_periods.py) · [Lean](UnequalPeriods.lean)

Let $D\ge1$ and $q\ge1024D$ be integers. For any two models with **different periods**, the joint law of $q-D$ stationary turns identifies the affinity among the pair when each has at most $q$ landings. The bound allows arbitrary positive rates, multiple landings in a residue and an unlimited total phase count. [The later proof](Uniform-Fraction.pdf) uses the same argument with narrower intervals to obtain $q\ge512D$, and also covers equal periods.

Move a block by the difference of periods. A short Laurent polynomial controls the correlations of this shift difference. Resolving the products at overlapping slots and applying Vandermonde interpolation shows that all short conditional laws repeat at the difference of periods outside one interval. Averaging two finite differences, first for the continued labels and then for the actual total-time transforms, gives the comparison without assuming that the step divides either period.

Run `python -B research/check_unequal_periods.py` for 34,000 gap transfers, 16,369 support masks, 72 tests with a nonzero square term, 18 recoveries of missing Fourier coordinates, 274 inserted observations and 24,086 identities for mixed groups. The polynomial tests use exact arithmetic modulo 257. From `lean/` run `lake env lean -DwarningAsError=true ../research/UnequalPeriods.lean` for 25 lemmas, including the coefficient step of the Vandermonde argument, the two finite averages and the length budget. OpenAI Codex assisted with the derivation and checks. The full proof awaits independent review.

## Omitting a fraction of a common period

[20 December 2026 draft](Equal-Periods.pdf) · [TeX](Equal-Periods.tex) · [Exact checks](check_equal_periods.py) · [Lean](EqualPeriods.lean)

Suppose the two periods are equal to $p\ge81$ and each residue has one landing in each model. The joint law of **$p-2-\lfloor p/250000\rfloor$ stationary turns** suffices at all positive rates. For example, with a period of one million this argument saves six turns. The [uniform bound](Uniform-Fraction.pdf) saves 1,953 turns at a landing bound of one million and covers mixed residues as well.

Splitting the observed tensors and counting their independent components reduces the problem to transforms in an affine plane. Orders of zeros and poles then put all but at most six distinct transforms on a line unless the whole set is already small. Expanding one rational function in two ways selects a single exceptional transform. Its positions can be matched by comparing short sums of cyclic frequencies. For a short aligned period the proof groups successive turns and uses induction.

Run `python -B research/check_equal_periods.py` for 128 marker averages recovered by exact power series, 8,177 support sets, 8,190 indicator words, 73,539 placements, 19,368 grouped lengths and 216 tensor decompositions. From `lean/` run `lake env lean -DwarningAsError=true ../research/EqualPeriods.lean` for 25 lemmas including the character identity, regrouping and the length budget for sparse Fourier supports. OpenAI Codex assisted with the derivation and checks. The full proof awaits independent review.

## A third-order obstruction for mixed landings

[20 December 2026 draft](Mixed-Frequencies.pdf) · [TeX](Mixed-Frequencies.tex) · [Exact checks](check_mixed_frequencies.py) · [Lean](MixedFrequencies.lean)

Let $q\ge10^{13}D$ with $D$ a positive integer. If two models agree on the joint law through $q-D$ stationary turns but differ in affinity, they have a common period $p>q-D$ and a mixed residue in at least one model. The continued labels of (2) must satisfy

$$
  \sum_i x_i^2 x_{i+j}\ne\sum_i (x'_i)^2 x'_{i+j}
$$

for some lag $j$. The differences are antisymmetric in the lag. Each label list has strictly more than $p/2$ nonzero Fourier coefficients, and any missing frequencies lie in one proper subgroup. The next two notes handle this last case. [The uniform proof](Uniform-Fraction.pdf) uses the bounded-length comparisons here and replaces the long-frequency argument.

The proof compares Fourier phases on a shortest sum of frequencies. For bounded lengths a matrix supported on repeated positions forces a single harmonic on a cyclic quotient. For long sums the boundary of a ball in the frequency group gives a narrow projection. Inserting transforms of several turns then suppresses high frequencies even when a group contains mixed landings.

Run `python -B research/check_mixed_frequencies.py` for 1,287 four-slot identities, 7,370 support sets including 20 cases of dimension two, 1,554 harmonic tests, 204 subgroups, 1,503 frequency comparisons and 167,283 arc counts. The Fourier calculations use a finite field of order 85,765,681. From `lean/` run `lake env lean -DwarningAsError=true ../research/MixedFrequencies.lean` for 34 lemmas, including the trace test, the three-point calculation, the boundary bound and the interpolation budget. OpenAI Codex assisted with the derivation and checks. The full proof awaits independent review.

## The active class of a repeated-slot discrepancy

[20 December 2026 draft](Active-Class.pdf) · [TeX](Active-Class.tex) · [Exact checks](check_active.py) · [Lean](ActiveClass.lean)

Take two real cyclic words with the same averages of all squarefree products through degree four. Let $H$ be generated by the lags with different third moments using one repeated position. For a nonzero discrepancy supported on one opposite pair, the label multisets agree. With two or more opposite pairs, separate rotations make the words identical outside a single coset of $H$. Each other coset has its own constant label. Both restrictions to the varying coset have every nonconstant Fourier coefficient nonzero.

The proof tests a position with a character average on a different coset. Commuting two finite differences forces all exceptional coefficients to vanish. Projecting in either order rules out variation on a second coset. For the record problem, averages on the shorter list with one transform inserted can include an additive term from other starts. Subtracting two choices of the same size removes it.

Run `python -B research/check_active.py` for 11,576 cyclic words up to rotation, eight additional lifted pairs, 2,704 overlap comparisons, 3,441 exact ranks and 3,040 probe insertions. From `lean/` run `lake env lean -DwarningAsError=true ../research/ActiveClass.lean` for 21 lemmas, including the elimination in (10) on any abelian group over a field. OpenAI Codex assisted with the derivation and checks. The full proof awaits independent review.

## A generating graph of repeated-slot discrepancies

[20 December 2026 draft](Third-Graphs.pdf) · [TeX](Third-Graphs.tex) · [Exact checks](check_third_graphs.py) · [Lean](ThirdGraphs.lean)

Suppose the lags with different third moments involving one repeated position generate the circle and include at least two opposite pairs. For positive cyclic lists, **agreement of product averages on at most five distinct positions implies agreement on all subsets**. On pages 3, 5 and 6, the translates form a basis. A nonedge reduces a product on two positions to an affine expression in those positions. In a clique of size at least six, a product on three positions reduces to terms on proper subsets of those three. Induction proves Theorem A. Together with [the active class](Active-Class.pdf) it handles any nonzero third-moment discrepancy.

Theorem B gives a separate structural result when the lists have more than $5\cdot10^{11}$ distinct values. Two identities on each triangle give a curve of degree at most two in each label. The proof constructs a common parametrization on the full circle or one parity class. Under the additional conditions on page 2 a passage-time probe distinguishes the two joint laws even at equal affinities. Pages 22–23 exhibit arbitrarily long scalar examples with identical averages on every subset and unequal repeated-position moments. Their physical realizability is not assumed.

Run `python -B research/check_third_graphs.py` for 78,047 vertex deletions across 311 graphs, 16,304 subsets, 19,815 reductions to lower orders, 5,356 rational pairs, 1,154 triangles, 59,246 coordinate recoveries, 128 binary assignments, 1,296 determinants and 156,848 probe placements. The rational calculations use a finite field of order 85,765,681. From `lean/` run `lake env lean -DwarningAsError=true ../research/ThirdGraphs.lean` for 39 lemmas including the zero-overlap representation, induction on subsets and the fixed-point argument in a function field. OpenAI Codex assisted with the derivation and checks. The full proofs await independent review.

## A uniform fraction of a stationary record

[20 December 2026 draft](Uniform-Fraction.pdf) · [TeX](Uniform-Fraction.tex) · [Exact checks](check_uniform_fraction.py) · [Lean](UniformFraction.lean)

For positive integers $D$ and $q\ge512D$, **the joint law of $q-D$ stationary turns identifies the affinity** at all positive rates in this class. The landing bound is $q$. The total number of phases is unrestricted. Combining this with the [two-turn saving](Uniform-Omissions.pdf) gives

$$
\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-\max\{2,\lfloor q/512\rfloor\}\qquad(q\ge81).
$$

This estimate first improves the two-turn saving at $q=1536$. The optimal window is still open. Pages 3–5 sharpen the support intervals in [the unequal-period comparison](Unequal-Periods.pdf). At equal periods the argument uses the short graph proof and pages 5–15 of [the Fourier comparison](Mixed-Frequencies.pdf). For a discrepancy requiring at least 500 frequencies, the growth of balls yields a character with small arguments on the Fourier support. Lifting those arguments to integers gives a finite quotient of diameter at most 100 after dividing out one step. A character on this quotient forces one harmonic on each class. Interpolation of actual passage transforms then covers every cluster of mixed landings.

Run `python -B research/check_uniform_fraction.py` for 165,888 interval comparisons, 2,948 graphs, 498,416 choices of radii, 630 lifted groups with 61,047 directed edges, 128,782 slot counts and 2,946 Fourier readings. The script detects 129 cases in which lifting enlarges the order of the cyclic quotient. From `lean/` run `lake env lean -DwarningAsError=true ../research/UniformFraction.lean` for 35 lemmas, including the logarithmic estimate, the character obtained from short paths and the expansion into products on distinct slots. OpenAI Codex assisted with the derivation and checks. The complete proof is on paper and awaits independent review.

## Short tests on two rotated grids

[20 December 2026 draft](Two-Grids.pdf) · [TeX](Two-Grids.tex) · [Exact checks](check_two_grids.py) · [Lean](TwoGrids.lean)

Suppose the two periods are equal to $p$, with at most $q$ landings in each model. At all positive rates, including mixed landings, **the joint law of $q-D$ stationary turns suffices when $q\ge44D$**. For example, at $q=4{,}400$ this comparison uses 4,300 turns. The [next note](Localized-Periods.pdf) supplies the other case, giving the same bound for arbitrary periods.

If $q/2<L<p$ and a collision with different affinities survives through $L$ turns, then the shortest sum of frequencies with differing phases has length

$$
3\le n<8+\frac{32p}{2L-q}.
$$

In particular $L\ge3q/4$ leaves only $n\le71$. A rank calculation inside the observed interval gives a lower bound on the Fourier support. Averaging graph distance along a shortest cycle yields a character with small angles on that support. Lifting this character and taking products on two classes forces a single harmonic on one varying class in any putative longer disagreement.

For a harmonic on the whole circle, $\lfloor q/2\rfloor+3$ turns distinguish the lists in (4) even at equal affinities. The terminal probe is just the transform of a sum of durations. The two lists of probe values interpolate to a single Laurent polynomial on two grids. When four intervals have one marked position in common their transforms factor through it. This identity restricts the polynomial degree until the spectral constraints on arcs between marks rule out the comparison.

Run `python -B research/check_two_grids.py` for 183 tests of the ranks of mode readings, 388 grid inversions, 74,880 shared intervals, 87,380 marked circles, 2,232,292 interpolation bounds and 40 shortest cycles with 8,389,182 smoothed pairs. From `lean/` run `lake env lean -DwarningAsError=true ../research/TwoGrids.lean` for 33 lemmas including two-grid interpolation over a field, the induction yielding the product identity and degree constraint, and the diameter estimates. OpenAI Codex assisted with the derivation and checks. The complete proof remains on paper and awaits independent review.

## A single interval of changes

[20 December 2026 draft](Localized-Periods.pdf) · [TeX](Localized-Periods.tex) · [Exact checks](check_localized_periods.py) · [Lean](LocalizedPeriods.lean)

Suppose the periods $p>r$ differ and each process has at most $q$ landings. For $D\ge1$ and $q\ge38D$, **the joint law of $q-D$ stationary turns identifies the affinity**, including models with mixed landings. Combining this with [the equal-period comparison](Two-Grids.pdf), [the two-turn saving](Uniform-Omissions.pdf) and [the lower bound](Stationary-Turns.pdf) gives

$$
\lfloor q/2\rfloor+1\le N_{\rm st}(q)\le q-\max\{2,\lfloor q/44\rfloor\}\qquad(q\ge81).
$$

The improvement starts at $q=132$. For example, with 4,400 landings the bounds are 2,201 and 4,300 turns at all rates and periods. The sharp uniform length is open.

Let $e=p-r$. If both lists of continued labels have least periods $p,r\ge q-D$, agreement forces $x_i=x_{i+e}$ outside a single interval of at most $D+1$ positions on each circle. The same origins work for every admissible test of width up to $4D$, with a correspondingly enlarged interval. Placing a further label on each side of the test constrains its periodic remainder. The two extreme entries of the resulting difference give a single nonzero term in the autocorrelation, which determines the width without requiring a sign condition. A test supported near the break then reads the mean duration transform over the repeating part. Comparing full cycles completes the proof.

Run `python -B research/check_localized_periods.py` for 25,025 opposite placements, 41,023 changes of adjacent gaps, 45 fractional linear examples, 6,936 evaluations at missing frequencies, 4,368 extreme pairs and 16,062,976 probe placements on 267 circles. Of those circles, 120 have length indivisible by $e$ and 18 include mixed sites. From `lean/` run `lake env lean -DwarningAsError=true ../research/LocalizedPeriods.lean` for 37 lemmas including simultaneous coefficient comparison, interpolation at missing frequencies, support bounds from the extreme terms, the slope calculation and extraction of a probe mean. OpenAI Codex assisted with the derivations and checks. The full proof remains on paper and awaits independent review.

## What a three-turn ambiguity would require at four landings

[20 December 2026 draft](Four-Landings.pdf) · [TeX](Four-Landings.tex) · [Finite proof](check_four_landings.py) · [Lean](FourLandings.lean)

With at most four landings, **three stationary turns suffice for any model of at most 133 phases** against every competitor with the same landing bound. Three is sharp in this class by the two-turn examples in [the period calculation](Stationary-Turns.pdf). The unrestricted answer remains three or four.

An ambiguity would require the same minimum number $\ell$ of jumps between successive records at all eight landings. Both models would have the same quadratic field, with squarefree defining polynomial of degree $2g+2$ for $g\ge2$. At least $2g+10\ge14$ distinct energies would have to carry landing spectral atoms in both models. Each total phase count must be at least $130+4\ell$.

Pages 4 to 11 count the orders of eight conditional transforms, a determinant and a quadratic differential, then use a resolvent estimate on the physical branch. Pages 12 to 15 give an exhaustive integer calculation needed for the bounds. Run `python -B research/check_four_landings.py` from the root for the proof over 3,528 local patterns, 277 interval states, 760 pole vertices, 3,408 moves and 11,637 retained histories per square. From `lean/` run `lake env lean -DwarningAsError=true ../research/FourLandings.lean` for 25 lemmas on selected algebraic and counting steps. The finite enumeration and analytic arguments are outside Lean. OpenAI Codex assisted with the draft and checks. The proof awaits independent review.

## When half the landing bound plus one turn determines the affinity

[20 December 2026 draft](Generic-Windows.pdf) · [TeX](Generic-Windows.tex) · [Exact checks](check_generic_windows.py) · [Lean](GenericWindows.lean)

Let $q\ge4$ and $m=\lfloor q/2\rfloor$. In every fixed embedded jump chain, hold all mean waiting times fixed except those at the recurrent landing phases. For a model of $n$ phases there is a nonzero polynomial of degree at most $2nq(3q+1)$ in those free means. Outside its zero set **$m+1$ stationary turns identify the affinity**, even against models of arbitrary size with the same landing bound. This reaches the length in the earlier lower bound for the worst case. It leaves open whether exceptional rates can require more turns.

There is a uniform result at the same length when either model's continued labels have period at most $m$. A test of the observed correlations on page 4 recovers a valid period. For larger periods the proof uses two families of transforms on page 5. A projection separates the residues in just one model. A rank inequality handles unequal periods, with a separate Fourier argument for the extra position at odd bounds. Two determinants give the answer once the periods agree.

Pages 13 to 17 give a shorter generic window for periods $p>m$. Write $D=q-p$. Under the same one-sided hypothesis, the sufficient length drops to

$$
\min\{m+1,\ \max(3,D+2),\ \lceil D/2\rceil+4\}.
$$

In particular, three turns suffice at periods $q$ and $q-1$. Comparing two shifts after a branch change bounds the excess allowed for a longer competing period. A rank calculation with the Gram matrices of the shifted vectors then accounts for the remaining mixed residues.

Run `python -B research/check_generic_windows.py` for 207,520 binary-word comparisons, 36,848 pairs of lags, 16,485 root orders, 35 cyclotomic minors, 41,649 period triples, 18 Gram ranks, 44 pairs of shifts, 8 determinants and 28 mixed networks. From `lean/` run `lake env lean -DwarningAsError=true ../research/GenericWindows.lean` for 29 lemmas covering the block argument and selected algebraic steps. OpenAI Codex assisted with this draft and checks. The full identification proof awaits independent review.

## Stationary identification by residue blocks

[20 December 2026 draft](Residue-Blocks.pdf) · [TeX](Residue-Blocks.tex) · [Exact checks](check_residue_blocks.py) · [Lean](ResidueBlocks.lean)

Fix a first period $p$ and a common landing bound $q$. Assume that both lists of conditional transforms on page 2 are independent in the first model. This condition is generic for the recurrent holding means of each fixed jump chain. No independence condition or period restriction is imposed on the competitor. With $k=\lfloor q/p\rfloor$ and $h=\lfloor q/(2p)\rfloor$, the sufficient number of consecutive stationary turns is

$$
                 \max\{hp+1,4k+2\}.
$$

In particular **six turns suffice at every period $p>q/2$** under the stated hypothesis. For $p=51,q=100$ this improves the earlier generic bound from 29 to six. At $p\ge13,q\ge2p$ the bound is $hp+1$, sharp over the entire class with the independence property by the next construction.

A two-turn block restores the row conditional on the new residue. The resulting tensor comparison uses [Lovitz and Petrov, Theorem 4](https://arxiv.org/abs/2103.15633), with a proof on page 4. The uniform masses force a restriction on the competing period. At odd multiples of $p$, overlapping blocks and an average over the cyclic shifts by $p$ determine the missing variance.

Run `python -B research/check_residue_blocks.py` for 672 tensors, an example attaining the three-factor bound, 244 connected parts, 35,050 period comparisons, 1,772,791 overlaps and 207 cyclic averages. From `lean/` run `lake env lean -DwarningAsError=true ../research/ResidueBlocks.lean` for 15 lemmas. OpenAI Codex assisted with the derivation and checks. The full identification argument awaits independent review.

## Five turns at large period

[20 December 2026 draft](Five-Turns.pdf) · [TeX](Five-Turns.tex) · [Exact checks](check_five_turns.py) · [Lean](FiveTurns.lean)

For $q<2p$ the proposed bound drops to **five turns** if a single linear map sends the one-turn transforms from the individual recurrent landings of the first model to the coordinate vectors of their residues and the $Z_i$ are independent. These conditions hold generically by the separated holding times in [Generic-Windows](Generic-Windows.pdf). The weaker two-family assumption in [Residue-Blocks](Residue-Blocks.pdf) suffices for $q<5p/3$.

Equality in the three-factor splitting bound requires the competing period $r$ to satisfy $r=2p-\gcd(p,r)$. At $r=3p/2$ a sequence in the plane would have to admit an antipodal shift incompatible with its five lag identities. For the other ratios the second use of splitting forces too many landings in the class following each class of single landings. The argument does not establish optimality of five.

The [20 Lean declarations](FiveTurns.lean) include the contradiction from (7) and (8) in full. Run `python -B research/check_five_turns.py` for 203,090 part sizes, 61,875 candidate initial parts, 1,632 lag patterns, 440 shifted orbits and 349,524 cyclic budgets. OpenAI Codex assisted with the derivation and checks. The reduction from stationary laws to these finite conditions awaits independent review.

## Hiding the affinity at multiples of a period

[20 December 2026 draft](Sparse-Splits.pdf) · [TeX](Sparse-Splits.tex) · [Checks and rate generator](check_sparse_splits.py) · [Lean](SparseSplits.lean)

For each $p,h\ge1$ there are finite models of periods $p$ and $2hp$ agreeing on the entire joint law of $hp$ stationary turns. Their affinities differ by $\log(441/440)/(2hp)$. The first model satisfies the two independence conditions above. This is a worst-case example within that class. It leaves open the minimum window at almost every rate vector on a fixed graph.

Each model has one landing per residue. In the longer cycle two opposite slots use different duration laws averaging to the original one. The proof constructs six physical links whose terminal equations are compatible in any allowed order. A path with three internal vertices supplies three signed residues with two vanishing moments.

Run `python -B research/check_sparse_splits.py` for exact checks of 34 pole rows and 102 residues, 114 schedules and 3,990 opposite pairs of windows. Rates are independently assembled to test 72 terminal equations numerically at 85-digit precision. From `lean/` run `lake env lean -DwarningAsError=true ../research/SparseSplits.lean` for 18 lemmas. OpenAI Codex assisted with the derivation and checks. The network construction and passage proof await independent review.

## Two landings can hide the affinity of a stationary turn

[20 December 2026 draft](Two-Landings.pdf) · [TeX](Two-Landings.tex) · [Checks and rate generator](check_two_landings.py) · [Lean](TwoLandings.lean)

The stationary threshold is exactly **two** when at most two landing states are allowed. A renewal chain with four phases and an alternating chain with thirteen phases have the same single-turn law. Their affinities differ by $\frac12\log(441/440)$, and the lag-one covariances are $0$ and $-1/121$. For the upper bound the exact law of the two-turn total alone suffices by the preceding note.

The construction realizes negative residues in an effective transfer function by pairing each with an earlier positive residue. Each pair uses two internal vertices with positive rates in both directions. Run `python -B research/check_two_landings.py --rates` from the root for exact polynomial and sign checks, independent numerical passage solves and the 17 rate pairs. The printed rates are rounded. The formulas on pages 3 to 6 specify them exactly. From `lean/` run `lake env lean -DwarningAsError=true ../research/TwoLandings.lean` for nine lemmas, including both boundary identities. OpenAI Codex assisted with this draft and checks. The network construction and passage proof await independent review.

## Do two turns identify the affinity with three landing phases?

[20 December 2026 draft](Three-Landings.pdf) · [TeX](Three-Landings.tex) · [Exact checks](check_three_landings.py) · [Lean](ThreeLandings.lean)

With at most three landings and stationary starts, two consecutive durations identify the affinity whenever their joint law is exchangeable. Otherwise there are at most **two** candidate values. A quartic and a test of the two possible orientations give the initial list. An extreme real pole bounds the number of period-three triples by two. If two such triples coexist, a count of critical points rules out the additional period-two value. A matrix resolvent bound also excludes one of the two orientations with a repeated continued value in a period-three versus period-two comparison. The other orientation requires a double pole or zero of a branch product. The example on page 23 recovers $\frac13\log 16$ from an asymmetric pair.

**Generic uniqueness for every embedded jump chain.** Fix all channel probabilities and the mean holding times away from the landings. As a function of the landing holding means, nonuniqueness requires a proper affine equation in period two. In period three it requires either a proper affine equation or a nonzero polynomial equation of degree at most three. Thus a joint density on the free holding means gives uniqueness almost surely, even against models with different graphs and jump probabilities. Pages 19 to 22 give the proof.

A collision would require a period-three model with the same minimum jump count from every landing to the next record. Two different period-three values would also require identical nonreal zeros and no simple real poles of the physical conditional transforms away from the branch points. The general choice between two and three turns remains open.

Run `python -B research/check_three_landings.py` from the root for two exact rate examples, symbolic identities, 3,240 minor checks, 1,944 local order patterns, 4,096 degree bounds, two discriminants, 64 mixed resolvent identities, 60 embedded triples and 16 differentiated passage systems. From `lean/` run `lake env lean -DwarningAsError=true ../research/ThreeLandings.lean` for twenty-nine algebraic lemmas. OpenAI Codex assisted with this draft and checks. The resolvent and analytic continuation proofs await independent review.

## Scalar observations in finite networks

[20 December 2026 draft](Finite-Network-Queries.pdf) · [TeX](Finite-Network-Queries.tex) · [Exact checks](check_network_queries.py) · [Lean](NetworkQueries.lean)

For models with total state bounds $n,m$ and landing bounds $u,v$, choose the same list of $D=2(um+vn-uv)$ paid observations for each of the first $u+v-1$ cumulative times. The list can give moments at zero, Laplace values at positive nodes or successive derivatives. Agreement forces equal affinities. The common bound $n,q$ uses at most $2q(2q-1)(2n-q)$ scalar entries. Even one landing needs order $n$ queries. These counts concern exact data and generally leave a gap in the constants.

The proof uses the first positive pole of the generating function by turn number. A polynomial comparison of the two tilted generators bounds the number of common values and derivatives of that pole. A known common divisor of the closed counts gives a shorter list. Pages 6 to 8 give a separate bound for comparing a single total-time law. This permits retaining the shortest observation windows from [the period calculation](Stationary-Turns.pdf).

Run `python -B research/check_network_queries.py` from the root. It checks 2,304 degree comparisons, 18 examples attaining the algebraic degree, 15 passage systems, pole derivatives, the spectral product and ten one-landing Jacobians. Run `lake env lean -DwarningAsError=true ../research/NetworkQueries.lean` from `lean/` for nine lemmas including the degree loss in each Sylvester determinant term. OpenAI Codex assisted with the draft and checks. The analytic and probabilistic arguments await independent review.

## Fixed queries and the placement of side states

[20 December 2026 draft](Multiple-Collisions.pdf) · [TeX](Multiple-Collisions.tex) · [Exact checks](check_collisions.py) · [Lean](MultipleCollisions.lean)

Let $m\ge3$ bound the ring size, $d\ge1$ the number of side states and $h$ the number of ring sites carrying attachments. Put $k=m+2d$, $a=\lfloor(m-1)/2\rfloor$, and let $\eta=1$ if both $m$ and $d-a$ are odd, zero otherwise. The proposed fixed-list bounds are

$$
 k+1+\min(2d,d+a-\eta)
 \ \le\ p_h(m,d)\ \le\
 \min(m+6d+1,2m+4d-2\lceil d/h\rceil)\qquad(2\le h\le m).
$$

The upper bound also holds for $h=1$. The lower construction works against every fixed list, including confluent nodes. The adaptive threshold is $k+2$. For $m\ge2d+1$ the gap is at least $2d-1$. The ceiling on page 7 is for the transverse construction at zero reverse rates. General fixed optimality remains open.

A sharp family follows from the gap count on pages 9–10. Suppose some ring site carries all but at most $j$ side states. If $3\le m\le2(d-2j)+1$, the precise count is $2m+2d+2j$. The main site need not be known. With $m=5,d=10$ this gives 30, 32, 34, 36 and 38 queries as $j$ increases from zero to four.

The exact checks cover 4,096 sizes, 17,920 placement budgets, 102 simple root brackets and 35 nonvanishing minors. Nine Lean lemmas include the interpolation equivalence, the partial derivative of the barycentric sum, the nonsingular minor and consequences of the gap counts. Root placement, spectral interlacing and perturbation to strictly positive rates require mathematical review. OpenAI Codex assisted with the derivation and checks.

## Earlier fixed observations in the ring model

[18 December 2026 draft](Fixed-Queries.pdf) · [TeX](Fixed-Queries.tex) · [Exact checks](check_fixed.py) · [Lean](FixedQueries.lean)

For $m\ge3,d\ge1$, order two models by $\rho=e^{-A}$ and retain one pole in each occupied spectral gap of the larger-$\rho$ model. A polynomial makes the continuous spectral contribution positive and all surviving residues of the subtracted rational term nonnegative. Squaring the other denominator leaves a polynomial part of degree at most $2m+4d-3$. This gives the fixed upper bound $2m+4d-2$. The companion's $m+6d+1$ can still be smaller. The new comparison requires two physical models. The companion's free linear relaxation uses a stronger uniqueness statement.

At $(m,d)=(3,1)$ the new bound and the transverse construction below give a sharp count of eight fixed observations. The paper gives seven for adaptive observations. The new draft revisits the lower construction with an explicit shifted polynomial and a two-equation perturbation of positive rates. These are exact population queries.

Run `python -B research/check_fixed.py` from the root. The script checks 17,140 gap patterns, the shifted seed, and an eighth-order sign test from two physical four-state determinants. Seven Lean lemmas check parts of the degree, sign, stability and derivative algebra. They do not derive the spectral representation or the collision.

For the research notes, use `python verify.py --lean` after preparing the pinned dependencies. If the cache was fetched only for the original library, also run the following in `lean/`.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' ../research/*.lean | sort -u)
```

OpenAI Codex assisted with the proof draft, checks and presentation. Independent review is pending.

## How many consecutive turns determine the affinity?

[18 December 2026 draft](Landing-Phases.pdf) · [TeX](Landing-Phases.tex) · [Exact checks](check_phases.py) · [Lean](LandingPhases.lean)

The 18 December note bounded the worst-case length for individual landing-phase bounds $u,v$ with arbitrary fixed initial distributions between $u+v-\gcd(u,v)$ and $u+v-1$. The sharp length is $2q-1$ at a common bound $q$. The upper bound is also sharp for coprime bounds and when decreasing one of the bounds by one gives a positive coprime pair. The new lower example swaps two intervals and splits a counted crossing. The first visit starts on a particular landing, whereas later visits use the natural entrance distribution. Only the separate cumulative-time laws enter the upper bound.

With a stationary start by turn index, examples on $3L$ and $2L$ phases have identical joint laws through turn $L$ and distinct lag-$L$ covariances. Another construction makes the common window law a product. The proofs require unit-count crossings without overshoot and a single cycle affinity as in (1) of the note. The fixed scalar observations in the original ring model are treated separately above.

The exact checks cover 4,096 residue graphs, split crossings, exact first-step equations, local rate identities, stationary window samples and complete cyclic word counts through order five. The Lean lemmas include an alternative proof of the finite observation step by stabilization of kernels. The first-passage and analytic arguments remain separate.

From the repository root run `python -B research/check_phases.py`. From `lean/` with the pinned Mathlib cache run `lake env lean -DwarningAsError=true ../research/LandingPhases.lean`. These lemmas have their own axiom reports and are counted separately from the archived Lean modules. OpenAI Codex assisted with this draft and its checks. Independent review is pending.

## What can a single forward turn identify?

[Examples and fixed queries · first five pages of v2](Forward-Turns.pdf) · [TeX](Forward-Turns.tex) · [Lean](../lean/ForwardDissipation/Networks.lean) · [Symbolic checks](check_networks.py)

Research supplement to [the ring manuscript](../source/main.tex) and [its companion](../supplement/Forward-Dissipation-Companion.tex). This note separates a correction in the existing model from two network examples and a proposed query bound. The draft includes the chart and secant argument, explicit rates and the comparison of two consecutive turns. Independent review is pending.

## The companion proof

The [updated companion](../supplement/Forward-Dissipation-Companion.pdf) changes the case split in Proposition E. For a witness of finite support, the representing transform is rational. A surviving square-root term when $B>A$ or unbounded sublinear growth when $n<N$ would contradict rationality. Thus a finitely supported witness forces $B=A,n=N$. The converse is unnecessary and need not hold. An infinite-support witness always uses the zero-node quadrature rule, including the equality case. The assertion and the minimum number of leaves for strictly larger costs are unchanged.

The change is incorporated in the companion TeX and PDF. The main manuscript is unchanged.

## One landing, two routes

On a periodic lift, join consecutive roots by four steps with forward rate $u$ and backward rate one. Also connect them directly with forward rate $c$ and backward rate $c/u^4$. Both routes have affinity $4\log u$. A passage ends at the first visit to the next root, including paths which first go backwards. It always lands at a root. This is a shortcut across a period, outside the original class with side networks attached at one site.

For the Laplace transform $\phi(s)$, put $\rho=u^{-4}$, $D_0=1$, $D_1=s+u+1$ and $D_j=(s+u+1)D_{j-1}-uD_{j-2}$. The backward equation at internal sites gives the tridiagonal determinant $D_3$. The determinant with a multiplier $y$ per forward period is
$$
P-B(y+\rho/y),\quad P=(s+u+1+c(1+\rho))D_3-2u D_2,\quad B=cD_3+u^4 .
$$
Passage transforms from successive roots to a fixed target differ by a factor $1/\phi$ by the strong Markov property. Substitution gives $P\phi=B(1+\rho\phi^2)$ with $\phi(0)=1$. For $(u,c)=(2,1/2)$ the first three cumulants are
$$
(\mu,V,\kappa_3)=(128/47,15232/47^2,4316032/47^3).
$$
By the even block in the main paper's three-moment formula, every ring in its original class matching these data must satisfy
$$
A^2>\frac{12\mu^4}{2\mu\kappa_3-3V^2}
=\frac{196608}{24955}>(14/5)^2 .
$$
The shortcut has affinity $\log 16<14/5$ since the fourth Taylor polynomial for $\exp(7/10)$ exceeds two. For $(u,c)=(10,4)$ the determinant $2\mu\kappa_3-3V^2$ is negative, excluding every ring in the original class. Applying the original three-moment bound to such networks would give an incorrect inference.

## Several landing phases can hide the affinity

Use $z_0=a=1/2$, $t=s+z_0+z_0^{-1}$ and $z+z^{-1}=t$ with $0<z\le z_0$. Let $X=z(z+a)/(1+az)$. In symmetric coordinates a plain interval has terminal diagonal $H=t/2$ and off-diagonal $-C=-1$. A special interval uses direct coupling $a$ and one interior vertex with diagonal $t+2a$ coupled to both terminals by $\sqrt{1-a^2}$. Eliminating that vertex gives
$$
H=t/2-(1-a^2)/(t+2a),\qquad C=a+(1-a^2)/(t+2a).
$$
With $F=z$ on a plain interval and $F=X$ on a special interval, $2H=C(F+1/F)$ and $C(1/F-F)=1/z-z$. The two fluxes cancel at every shared endpoint. A positive solution therefore grows by $1/F$ per interval. Given this solution $r$ at zero, set each rate to the symmetric coupling times $r_j/r_i$. The zero equation supplies the escape rate and the rates are periodic. The positive solution at $s>0$ divided by $r$ and normalized at the target solves the discounted backward equation and is bounded to the left. Stopping gives the interval transform $[F]=F(s)/F(0)$.

Mark segments by counting a forward entry into the right endpoint from that segment and a negative count on reversal. Successive landing phases advance cyclically, so the stationary law of phases at turn times is uniform. It differs from choosing a random time in the continuous process.

| Period | Stationary single-turn transform | Affinity per counted segment |
|---|---|---|
| Four special singles and one plain–special double | $(4[X]+[zX])/5$ | $2\log(5/2)+(2/5)\log2$ |
| One plain double and one plain single | $([z^2]+[z])/2$ | $3\log2$ |

The transforms coincide identically by $X+azX=z^2+az$ and $X(0)=2/5$. The affinities differ since the per-period growth factors are $(5/2)^5\,2$ and $2^3$. This distinguishes observing the complete law of one turn from observing the sequence of phases or the joint law of several turns.

### A separating statistic

On a plain interval use forward and reverse rates $(2,1/2)$. On a special interval use $(5/4,1/5)$ on the direct edge, $(3/4,1)$ on the first interior edge and $(5/2,3/10)$ on the second. The four combinations of adjacent intervals satisfy the same discounted equation at a shared terminal. For two **consecutive** turns the difference of the transforms of the total time, I minus II in the order of the table, is

$$
\frac{3[X]^2+2[X][zX]}5-[z^2][z]
=\frac{3z^2(2z-1)^2(4z+5)}{4(z+2)^2}>0 \qquad(s>0).
$$

Because $z'(0)=-1/3$, this gives a variance difference of $14/75$ and a lag-one covariance difference of $7/75$. Drawing the start phase independently for each turn destroys this distinction. The result separates this pair. The subsequent note above treats reconstruction under a bound on the number of landing phases.

## Fixed queries in the original ring model

For $m\ge3,d\ge1$ set $k=m+2d$. The main Theorem 2 gives the adaptive count $k+2$. The companion Theorem B gives the fixed upper bound $\min(2k,m+6d+1)$. Pages 3–5 of the [review draft](Forward-Turns.pdf) propose a fixed lower bound $k+3$. The new draft above narrows the upper bound and revisits the four-state case. The key step in the lower bound is a **transverse common zero** of two prefix divided differences of $D^2\phi$ at orders $k+1,k+2$, including the free zero.

The explicit finite example treats $m=3,d=1$ at a forward limiting configuration. Let
$$
h_n=[t^n]\frac{(1-vt)^3}{(1-xt)(1-t)^3}.
$$
Then $h_7-xh_6=-3(v-2)(v-1)(5v-6)$. At $v=6/5$, $h_6$ has one simple root $x>v$, lying in $(1.34,1.35)$. At this root $h_8=9/125$ and $h_9=(9x+17)/125$. This example alone gives no global injectivity verdict for eight or nine queries.

The proof after Theorem B should be reviewed for the full-rank physical chart with positive reverse rates and all $d$ leaves present, continuation to arbitrary fixed nodes with multiplicities, and the secant step. In the latter, if $G(b,\rho)$ is the last two answers at fixed first $k$ answers $b$, the map $(G(b,\rho+h)-G(b,\rho))/h$ extends smoothly to $h=0$. Rank two at a zero permits the implicit function theorem to produce genuine collisions with $h\ne0$. A singular derivative without transversality would leave a gap.

## Reproduction

Run `python research/check_networks.py` with SymPy installed. It constructs the tilted matrix directly from rates, derives both moment examples, eliminates the special vertex, verifies the two transform identities and uses exact polynomial root counting for the limiting seed. It also checks the rational rates, the two-turn variance gap and the leaf factor. If the leaf launch is $b$, the return rate $1/v$ and the forward rate $w$, that factor is $1+s/w+(bv/w)s/(1+vs)$. The stopping argument and the continuation to the full physical chart require mathematical review. Keep the unrestricted bridge cone and heterogeneous entropy bounds in a separate network manuscript.
