# Forward cycle times and dissipation verification record

21 December 2026 · [Manuscript baseline](https://github.com/sunyrain/Forward-Dissipation/tree/aa0edc5dcf8e3e3ef210fa7aba838d650df2e642) · [中文审读](../Review.zh-CN.md) · [Research notes](../README.md)

The ring calculation concerns exact scalar observations. The landing-phase calculation concerns laws of successive passage times. The tests for one do not establish the assumptions of the other.

## Five conditional laws, 21 December 2026

The [calculation replay](logs/five-laws-20261221.txt) ran `python -B verify.py --full` with Python 3.12.16. Its opening count refers to the working manifest before the final documentation and logs. The three types of checks address different parts of the proof.

| Check | Scope |
| --- | --- |
| [Directed graphs](../five/checks/graphs.txt) | 18,684 labeled graphs after the rank and connectivity restrictions, independent of the period bound |
| [Three-phase reduction and isolated pairs](../five/checks/isolated.txt) | 19,683 pairs of three-letter words at 5 and 4. At 15 and 10 the isolated-pair branch has 30 scalar matches before swapping names and 3,184 partitions after reducing the remaining positions. |
| [Independent orbit counts and compiled replay](../five/checks/verification.txt) | The additional `certify.py --rebuild --jobs 6` run regenerated the 22 candidate files byte for byte. The 108,308,242,689 pairs and 67,498 second-pass inputs count the searches in the unequal-period note and the four stars at 15. Isolated pairs are separate. |

The [26 earlier axiom reports](logs/five-conditional-lean-20261221.txt) were matched against the identical [Lean source](../FiveConditionalLaws.lean) using the repository audit. The replay above did not recompile Lean. These reports cover selected implications in the zero-form draft. They do not certify the graph reduction, finite search or analytic inputs. See the [reproduction instructions](../five/README.md) for individual commands.

## Replay through the uniform two-omission argument

An [isolated replay of 155 files](logs/windows-20261220.txt) used `python -B verify.py --full --lean` with manifest hash `b50fc79fb8ae9d832870363a453cfacda4466bae221ac5fc279dcec1176654f8` before adding this log and its index entry. It includes the eight original modules, 76 public theorems, 11 private lemmas, kernel replay and 253 axiom reports across 15 standalone supplements.

| Draft | Selected checks in that run |
|---|---|
| [Uniform omissions](../Uniform-Omissions.tex) | 3,413 isolated sets with odd gaps, 27,054 triple placements, 8,978 vacancy configurations, 56 rank tests, 1,625 sparse supports and 3,612 marker products |
| [Residue blocks](../Residue-Blocks.tex) and [five turns](../Five-Turns.tex) | Projected matrix identities, tensor products, connected decompositions, central lags, rank and shift constraints |
| [Sparse splits](../Sparse-Splits.tex) | Assembled terminal equations at 85 digits, 114 schedules and 3,990 comparisons of opposite windows |

The uniform bound assumes a stationary law indexed by successive records. The five-turn result imposes additional independence assumptions. Those assumptions and physical realizability of examples require separate review in the mathematical arguments.

## Earlier replay on 20 December

The [full calculation and Lean log](logs/full-20261220.txt) records `python -B verify.py --full --lean` on an isolated copy of 117 files before this record was added. The SHA-256 of the manifest at that point was `e894e1e5e1a38628a8073705945306a2940c0a5308f28723062856ccaa7f74c0`. This run covers the six proof supplements through *Two Landings* and *Multiple Collisions*.

| Check | Scope |
|---|---|
| Stationary passage and finite observations | 46,971 and 33,594 first-step entries in the two families, six numerical continuation checks, 2,304 lists of centers and 15 matrix systems. |
| Two landings | Symbolic passage equations, exact signs at six poles and a separate numerical solve of the 13-state network at four arguments. |
| Fixed queries | 4,096 size pairs, 17,920 placement budgets, 102 simple-root brackets, 24 partial fractions, 28 derivative identities and 35 nonzero minors. |
| Formal checks | Kernel replay for the original eight modules, then 57 axiom reports across the six supplemental Lean files. These reports cover selected implications of the proofs. |
| [Experiment replay](logs/experiments-20261220.txt) | All seven tables match at relative tolerance `1e-9` and absolute tolerance `1e-11`. This replay reuses the archived inputs. |

For an updated check, run the commands under **Reproduction scope** below. Research claims on the physical parameter chart, global identification and analytic continuation still require mathematical review.

## Earlier record from 18 December

| Evidence | What was checked |
|---|---|
| [Symbolic calculations and experiment replay](logs/full.txt) | Six archived calculation tables, 17,140 gap patterns, 4,096 pairs of period bounds and 22,656 first-step equations. Seven exploratory tables also matched the archive at the original tolerances. |
| [Lean reports](logs/lean.txt) | The eight original proof modules passed the dependency audit and kernel replay, covering 76 public theorems and 11 private lemmas. The log ends with nine additional landing-phase lemmas and seven fixed-query lemmas. |

The spectral representation, perturbation argument and probabilistic identification still require a mathematical review. The empirical replay uses existing observations. No new trajectories were collected.

### Check the two earlier drafts

~~~sh
python -B research/check_fixed.py
python -B research/check_phases.py
~~~

Both scripts use SymPy from the root requirements. See [the research notes](../README.md) for the three extra Mathlib imports when using a partial cache.

## Reproduction scope

Run the commands from the repository root. See the [reproduction guide](../../docs/README.md) and [Lean setup](../../lean/README.md) for prerequisites. `python -B verify.py` checks the current SHA-256 manifest. `python -B verify.py --full` runs the finite checks. `python -B verify.py --lean` runs the original audit and supplemental lemmas. The separate `python -B verify.py --experiments` command uses the [experiment dependencies](../../experiments/requirements.txt).

The recorded runs used Python 3.12.16 on macOS arm64 and Lean 4.36.0 with the pinned Mathlib revision. Logs reflect the files present during each run, before this record was added. Local paths and whitespace have been normalized. These checks cover the stated calculations and formal implications. The research drafts await independent mathematical review.
