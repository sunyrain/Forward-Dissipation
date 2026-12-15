# The least dissipation compatible with forward cycle times

Jiangjie Qiu · Yaotian Yang · Honghao Chen

Department of Chemical Engineering, Tsinghua University

[Read the manuscript (v5, PDF)](Forward_Dissipation_v5.pdf) · [LaTeX source](paper.tex) · [Code and examples](anc/README.md) · [Simulation tables](data)

How much entropy does a motor produce per net forward turn? The clock starts at a ring site and stops when the motor first reaches the site one period ahead. The motor can move backward any number of times before the clock stops.

The model is a finite, nearest-neighbor Markov ring with positive affinity. Each site may carry a reversible network connected to the ring only through that site. The complete passage-time law identifies the affinity $A$, measured in units of $k_{\mathrm B}$ per net turn. With unrestricted finite network size, any feasible finite list of initial moments, Laplace values and initial Poisson count probabilities admits **every affinity strictly above a computable infimum**. Theorem 1 gives the generalized eigenvalue formula and Section 6 constructs the networks.

## What four moments tell us

Consider the three-site ring with forward rate 9 and backward rate 1 at every site. Hold its first four population moments fixed.

| Allowed models | What the same four moments imply |
| --- | --- |
| A three-site ring without branches | The affinity is uniquely determined as $6\log 3 \approx 6.591674$. |
| Finite rings of unrestricted length with reversible side states | The compatible affinities form an open half-line with endpoint $A_4 \approx 6.557256$. |
| Three ring sites with reversible side states and the original tail decay rate 4 | Two leaves per site suffice to match the four moments at twice the original affinity, $12\log 3$. |

The first row follows from the bare-ring reconstruction in [*Information, Kinetics, and Statistical Cost of Net-Cycle Timing*, Theorem L1](https://github.com/LUOLINGc325/EDGE-Public/blob/e8c8bff0bca32ec571aef5a1fe9fbc52a1880491/papers/unicyclic-passage-inverse-geometry/paper.md?plain=1#L990-L1013). The other rows use Theorems 1 and 2 of this manuscript. Run `python anc/certify.py` to check the endpoint and the doubled-affinity construction in rational arithmetic.

## Find a result

| Question | Manuscript | Implementation |
| --- | --- | --- |
| Which affinities fit exact data? | Sections 2–6 | [cost.py](anc/cost.py), [certify.py](anc/certify.py) |
| Which clock rates recover the cost? | Sections 7–8 | [clocks.py](anc/clocks.py) |
| When can different costs give indistinguishable times? | Sections 9–10, 16 | [verify_extensions.py](anc/verify_extensions.py) |
| How do passive states change cumulant bounds? | Section 11 | [fluctuations.py](anc/fluctuations.py) |
| What can a finite sample establish? | Sections 12–15 | [certify_clock.py](anc/certify_clock.py), [pulse.py](anc/pulse.py), [count_certificate.py](anc/count_certificate.py) |

Section 11 compares the fixed-affinity, mean and variance envelope with [Li and Yeroushalmi's all-order bounds for bare rings](https://github.com/brandonlign/first-passage/blob/2969fc12c4dd505bc0089cf03a950e9d5b83ce81/paper/main.tex#L251-L280). The six-state example crosses both bare-ring thresholds without adding a driven cycle.

For related limits on inference, see the [upper-confidence obstruction for a resolved transition pair](https://github.com/cct1123/markov-thermodynamic-identifiability/blob/710b992dc8b34c449e994a37bf899f3af149a8db/manuscript/main.tex#L287-L299) and [Aznagulov's bounds for hidden Markov realizations](https://arxiv.org/abs/2609.14623v2). Here the observer records the time of a net forward turn or the number of ticks during that turn.

For empirical observations, use the [finite-sample procedures](anc/README.md#sequential-inference-and-class-exclusion) with independent complete turns. Substituting sample moments in the population formula gives no coverage guarantee. Section 10 treats arbitrary exponential mixtures separately, where the full law can admit more than one affinity.

## Reproduce the results

Run these commands from the repository root with Python assertions enabled. The first two checks use only the standard library.

```sh
python anc/certify.py
python anc/count_certificate.py
```

For the full run, use a Python 3.12 environment. The reference run used CPython 3.12.10.

```sh
python -m pip install -r anc/requirements.txt
python anc/reproduce.py
python data/export_tables.py
```

The runner prints the [reference checks](anc/checks.txt) and regenerates both PDFs in [figures](figures). The export script regenerates the four CSV files. All data are synthetic. Panels [2a](data/figure2a_summary.csv) and [2b](data/figure2b_summary.csv) use independent sets of 256 streams. Stream IDs match methods within a panel only. The pilot in panel 2b uses 512 turns for rate selection and 99,488 fresh turns for inference.

The supplied figures and embedded bibliography suffice to build the manuscript with pdfLaTeX. Run `pdflatex paper.tex` three times to produce `paper.pdf` and resolve cross-references.
