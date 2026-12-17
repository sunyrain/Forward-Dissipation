# One bit per turn for forward dissipation

[Research note (PDF)](Forward-Dissipation-Companion.pdf) · [LaTeX](Forward-Dissipation-Companion.tex) · [Main manuscript](../Forward-Dissipation.pdf) · [Repository overview](../README.md)

This companion note uses the spectral identity in Section 5 of the main manuscript. Its theorems are numbered separately. Section references marked § point to the main manuscript.

The 17 December revision separates finite and infinite support in the proof of Proposition E. The [network research note](../research/README.md) discusses the fixed-list gap after Theorem B. The original main PDF is unchanged.

## What can a detector record?

Suppose we observe $\ell$ independent completed turns. The detector can run a Poisson clock during each turn, even if the total duration is unavailable.

| Detector | What is stored per turn | Question in the note |
| --- | --- | --- |
| One-bit clock | Whether the clock ticked at least once | Can pilot observations guide the choice of a single rate for the second batch? |
| Fixed local encoder | One of $M$ possible symbols, with the encoding rules chosen in advance | What precision is lost without feedback? |
| Capped counter | The tick count up to $J$, with one symbol for all counts at least $J$ | How large must the cap be near stall? |

Theorems 1 and 2 assume bounded network size and a known positive lower and finite upper bound on every present rate. Clock rates may decrease with sample size in Theorem 1. The fixed-encoder comparison excludes coding across turns. Both theorems budget **completed turns**. At zero affinity the mean time to finish a turn is infinite.

The note also studies exact fixed and randomized queries (pp. 3–5), two-sided confidence sequences under a degree bound (p. 6), and the joint effect of a length bound and an exact tail rate (pp. 16–17). The uniform risk statements have stronger assumptions than the exact-query results.

## Reproduce the examples

From the repository root, with the dependencies in [requirements.txt](../requirements.txt) installed, run

```sh
python supplement/check_extensions.py --csv
python supplement/one_bit_demo.py --csv
python supplement/linear_inference.py
```

- [check_extensions.py](check_extensions.py) uses rational arithmetic for selected interpolation matrices, a matched mean–variance–tail example, the nonrational three-site test for Proposition E, and [information at stall](stall_information.csv). The last conversions to decimals use floating point.
- [one_bit_demo.py](one_bit_demo.py) computes [24 risk comparisons](one_bit_risk.csv) by summing binomial probabilities in a known homogeneous three-site family. This worked example uses its analytic inverse. The pilot constants were selected after exploration.
- [linear_inference.py](linear_inference.py) exercises the calibration and two confidence programs. Floating-point solver results are diagnostic. At small sample sizes the confidence set may span the entire range.

These checks cover explicit examples. The general bounds require the proofs in the note. To typeset the PDF, run `pdflatex Forward-Dissipation-Companion.tex` twice inside this directory.
