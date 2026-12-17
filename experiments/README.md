# Forward cycle times

The inputs and results below are exploratory. Use a fresh working copy for reproduction. Some programs regenerate the archived tables in place. The [experiment requirements](requirements.txt) are separate from the [main checks](../docs/README.md).

## Check the stored tables without overwriting them

From the project root with Python 3.12, install `python -m pip install -r experiments/requirements.txt` and run `python verify.py --experiments`. The [replay program](replay.py) starts with no output tables in a temporary directory. It compares the set of files, row and column counts and nonnumeric fields exactly. Floating values use `math.isclose` with relative tolerance `1e-9` and absolute tolerance `1e-11`. Platform differences in optimization or random simulation can still matter. This check is separate from the proofs.

## Reproduce

Run these commands from this directory with Python, NumPy, SciPy, Numba, Matplotlib, Requests and openpyxl. The included observations allow an offline run. The sibling calculations directory provides the estimators.

```sh
python -B measurements.py
python -B double_dot.py
python -B check_bounds.py
```

To rebuild the observation archive from public sources, run `python -B measurements.py --fetch`. The loader checks each input against its SHA-256 digest. It requests only the small portion of the Zenodo archive that holds the step files and directory.

## Measured motor records

* [Kobayashi, Ueno, Okazaki and Noji, Figure 2b](https://doi.org/10.1038/s41467-023-37182-9) and [source workbook](https://pmc-oa-opendata.s3.amazonaws.com/PMC10066207.1/41467_2023_37182_MOESM4_ESM.xlsx). The `fig2b` array contains columns A through D from sheet Figure 2B, in seconds and revolutions. All three displayed traces are included.
* [Rieu and colleagues, passive bearing data](https://doi.org/10.5281/zenodo.20088460) and [paper](https://doi.org/10.1038/s41467-026-74079-9). The other arrays retain the original `peaks` and `m` entries from all six `main_motors/step_filtered` files. We divide sample indices by 250,000 and treat step levels as degrees, consistent with the angular spacing reported by the authors. We skip zero-duration intervals. These records serve as a passive control.
* Both sources use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The observation archive extracts and repackages their numerical data. All passage times, control summaries and plots are derived here.

For each active trace, start one turn above its initial reading. Record the first crossing of each successive whole-turn level and difference adjacent times. A reverse step delays the next passage. We interpolate within the two bracketing frames and also retain the first observed frame. The initial partial period is discarded. The time from the last crossing to the end remains right censored. A long pause followed by a completed crossing stays in the data. The first trace contains one interval of about 17.6 seconds.

`turns.csv` lists periods and `traces.csv` reports their summaries for offsets of zero, one quarter, one half and three quarters of a turn. The offset sequences overlap. Only the zero-offset counts enter the main report. `controls.csv` contrasts net displacement and accumulated absolute motion. The measured traces are selected illustrations subject to inhibition, finite frame rate and potentially changing kinetics. They do not establish independent, identically distributed complete periods or a known affinity. We make no experimental entropy estimate.

## Synthetic calibration

[Utsumi and colleagues, Eq. 10 and the rates below it](https://arxiv.org/pdf/0908.0229#page=3) give the inputs for a three-state double quantum dot. The forward order is L, R, D, L. With forward and reverse rates indexed by departure state, use (1.8, 4, 1.5) and (1, 1.7, 0.3) per millisecond. The affinity is the natural logarithm of the ratio of cycle products. For products p and q, exit rates s and the sum K of the second-order principal minors of the negative generator, the timing law gives

    mean = K / (p − q)
    variance = ((p + q) mean² − 2 sum(s)) / (p − q).

These are conditional model values. We do not propagate uncertainty in the published rates. Every simulated first passage reaches a net displacement of three sites, including backwards excursions.

`reference.csv` holds population quantities. `streams.csv` contains 128 independent simulations with nested prefixes. `bounds.csv` gives method-specific 5th, 50th and 95th percentiles across streams, excluding model rejections. Each method uses a fixed rate of 0.5 per millisecond and its own 5 percent error budget. These percentiles describe the simulation. `rounding.csv` repeats the first stream at each prefix with the outward-rounded implementation. Comparing methods here gives no joint coverage claim across methods.

## Use of large language models

OpenAI Codex prepared and ran these calculations, drafted the analysis and produced the figures. Independent review is pending.
