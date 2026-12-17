# Reproducing the paper

[Paper](../Forward-Dissipation.pdf) · [Overview](../README.md) · [Citation](../CITATION.cff)

The numerical tests regenerate both figures and compare six CSV files. Lean checks the eight-moment example and parts of the inverse problem. The interpretation of the transforms as physical first-passage laws requires separate justification.

[Worked examples](../calculations/README.md) · [Simulation tables](../calculations/data/README.md) · [Companion calculations](../supplement/README.md)

## Run the checks

Run these commands at the repository root using Python 3.12 with assertions enabled. The first command uses only the standard library. The calculations use the pinned packages in a separate Python environment.

```sh
python verify.py
python -m pip install -r requirements.txt
python verify.py --full
```

For formal verification, install the toolchain and Mathlib cache described in the [Lean guide](../lean/README.md). Then run `python verify.py --lean`. The [recorded audit](../lean/checks.txt) covers 76 public theorems, including intermediate results.

### Additional check

```sh
python calculations/eight_moments.py
```

Compare the first nine moments of two motors using only the Python standard library. The simulations use synthetic data. The main PDF alone carries the CC BY license.

## Build and inspect

Run `python source/build.py` with pdfLaTeX available. It builds [the manuscript](../source/main.tex) in a temporary directory and saves `build/Forward-Dissipation.pdf`. The archived paper stays at the repository root.

| Location | Contents |
| --- | --- |
| [source](../source/) | Main LaTeX source and typesetting tools |
| [calculations](../calculations/) | Calculation scripts and inputs |
| [checks](../checks/) | Reproduction records and packaging tools |
| [lean](../lean/) | Proofs, dependency pins and axiom audit |
| [docs](./) | Reading material and [illustrations](figures/) |
| [supplement](../supplement/) | Companion note and sample calculations |

[SHA256SUMS.txt](../SHA256SUMS.txt) covers the public files except the manifest itself. Maintainers can refresh it with `python checks/package.py --manifest-only` after reviewing and staging the intended files. Run `python checks/package.py` to create a local repository ZIP from that inventory.

## Additional checks in the 17 December snapshot

The [network check](../research/check_networks.py) builds a tilted generator, checks the four interfaces of two marked networks and evaluates the fixed-list seed. The stopping and continuation arguments remain subject to review.

The [review draft](../research/Forward-Turns.pdf) and [standalone source](../research/Forward-Turns.tex) are separate from the main PDF. To typeset the note in a working copy, run `pdflatex -no-shell-escape -halt-on-error Forward-Turns.tex` twice from `research/`.

The [experiment directory](../experiments/README.md) has a separate [environment](../experiments/requirements.txt). The standard verification command checks the stored files by hash. Run `python verify.py --experiments` from the repository root to recompute the exploratory tables in temporary storage. Direct simulation commands can write new tables in place.

## Other papers in this project

[AB-Annihilation](https://github.com/sunyrain/AB-Annihilation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
