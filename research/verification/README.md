# Forward cycle times and dissipation verification record

18 December 2026 · [Manuscript baseline](https://github.com/sunyrain/Forward-Dissipation/tree/aa0edc5dcf8e3e3ef210fa7aba838d650df2e642) · [中文审读](../Review.zh-CN.md) · [Research notes](../README.md)

The ring calculation concerns exact scalar observations. The landing-phase calculation concerns laws of successive passage times. The tests for one do not establish the assumptions of the other.

| Evidence | What was checked |
|---|---|
| [Symbolic calculations and experiment replay](logs/full.txt) | Six archived calculation tables, 17,140 gap patterns, 4,096 pairs of period bounds and 22,656 first-step equations. Seven exploratory tables also matched the archive at the original tolerances. |
| [Lean reports](logs/lean.txt) | The eight original proof modules passed the dependency audit and kernel replay, covering 76 public theorems and 11 private lemmas. The log ends with nine additional landing-phase lemmas and seven fixed-query lemmas. |

The spectral representation, perturbation argument and probabilistic identification still require a mathematical review. The empirical replay uses existing observations. No new trajectories were collected.

## Check the two drafts

~~~sh
python -B research/check_fixed.py
python -B research/check_phases.py
~~~

Both scripts use SymPy from the root requirements. See [the research notes](../README.md) for the three extra Mathlib imports when using a partial cache.

## Reproduction scope

Run the commands from the repository root. See the [reproduction guide](../../docs/README.md) and [Lean setup](../../lean/README.md) for prerequisites. `python -B verify.py` checks the current SHA-256 manifest. `python -B verify.py --full` runs the finite checks. `python -B verify.py --lean` runs the original audit and supplemental lemmas. The separate `python -B verify.py --experiments` command uses the [experiment dependencies](../../experiments/requirements.txt).

The recorded runs used Python 3.12.16 on macOS arm64 and Lean 4.36.0 with the pinned Mathlib revision. Logs reflect the files present during each run, before this record was added. Local paths and whitespace have been normalized. These checks cover the stated calculations and formal implications. The research drafts await independent mathematical review.
