# Research notes

[中文审读与待解问题](Review.zh-CN.md) · [Verification record](verification/README.md)

## Fixed observations in the ring model

[18 December 2026 draft](Fixed-Queries.pdf) · [TeX](Fixed-Queries.tex) · [Exact checks](check_fixed.py) · [Lean](FixedQueries.lean)

For $m\ge3,d\ge1$, order two models by $\rho=e^{-A}$ and retain one pole in each occupied spectral gap of the larger-$\rho$ model. A polynomial makes the continuous spectral contribution positive and all surviving residues of the subtracted rational term nonnegative. Squaring the other denominator leaves a polynomial part of degree at most $2m+4d-3$. This gives the fixed upper bound $2m+4d-2$. The companion's $m+6d+1$ can still be smaller. The new comparison requires two physical models. The companion's free linear relaxation uses a stronger uniqueness statement.

At $(m,d)=(3,1)$ the new bound and the transverse construction below give a sharp count of eight fixed observations. The paper gives seven for adaptive observations. The new draft revisits the lower construction with an explicit shifted polynomial and a two-equation perturbation of positive rates. These are exact population queries.

Run `python -B research/check_fixed.py` from the root. The script checks 17,140 gap patterns, the shifted seed, and an eighth-order sign test from two physical four-state determinants. Seven Lean lemmas check parts of the degree, sign, stability and derivative algebra. They do not derive the spectral representation or the collision.

For the two new notes, use `python verify.py --lean` after preparing the pinned dependencies. If the cache was fetched only for the original library, also run the following in `lean/`.

```sh
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Prod
```

OpenAI Codex assisted with the proof draft, checks and presentation. Independent review is pending.

## How many consecutive turns determine the affinity?

[18 December 2026 draft](Landing-Phases.pdf) · [TeX](Landing-Phases.tex) · [Exact checks](check_phases.py) · [Lean](LandingPhases.lean)

For individual landing-phase bounds $u,v$ with arbitrary fixed initial distributions, the necessary worst-case length lies between $u+v-\gcd(u,v)$ and $u+v-1$. The sharp length is $2q-1$ at a common bound $q$. The upper bound is also sharp for coprime bounds and when decreasing one of the bounds by one gives a positive coprime pair. The new lower example swaps two intervals and splits a counted crossing. The first visit starts on a particular landing, whereas later visits use the natural entrance distribution. Only the separate cumulative-time laws enter the upper bound.

With a stationary start by turn index, examples on $3L$ and $2L$ phases have identical joint laws through turn $L$ and distinct lag-$L$ covariances. Another construction makes the common window law a product. The proofs require unit-count crossings without overshoot and a single cycle affinity as in (1) of the note. The fixed scalar observations in the original ring model are treated separately above.

The exact checks cover 4,096 residue graphs, split crossings, exact first-step equations, local rate identities, stationary window samples and complete cyclic word counts through order five. The Lean lemmas include an alternative proof of the finite observation step by stabilization of kernels. The first-passage and analytic arguments remain separate.

From the repository root run `python -B research/check_phases.py`. From `lean/` with the pinned Mathlib cache run `lake env lean -DwarningAsError=true ../research/LandingPhases.lean`. These lemmas have their own axiom reports and are counted separately from the archived Lean modules. OpenAI Codex assisted with this draft and its checks. Independent review is pending.

## What can a single forward turn identify?

[Five-page review draft](Forward-Turns.pdf) · [TeX](Forward-Turns.tex) · [Lean](../lean/ForwardDissipation/Networks.lean) · [Symbolic checks](check_networks.py)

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
