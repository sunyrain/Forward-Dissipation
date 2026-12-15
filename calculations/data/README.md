# The finite-sample experiment in Figure 2

[Figure 2 (PDF)](../../source/figures/sampling.pdf) · [Manuscript, §20](../../Forward-Dissipation.pdf) · [Simulation code](../sampling.py) · [Design and assumptions](../README.md#figure-2-and-simulation-design)

The synthetic motor is the three-site ring with forward rate 9 and reverse rate 1. Its entropy production per net turn is $6\log 3\approx 6.592$ in units of $k_{\mathrm B}$. The exact mean and variance give a lower bound of 4.8 when network size is unrestricted. We use 4.8 as a benchmark.

Each observation is a completed forward turn. The CSV files store **lower confidence limits** computed from groups of these observations. The error budget for each prespecified procedure is 0.05. The percentiles describe variation across simulation runs.

## Panel a · How much do we learn as the sample grows?

[Individual streams](figure2a_streams.csv) · [Summaries](figure2a_summary.csv)

Each of 256 independent streams contributes 22 rows. The row for `turns` equal to 10,000 uses the first 10,000 turns of that stream. These prefixes overlap. All five methods use the same simulated durations within a row, with a real or virtual Poisson clock of rate 4. The random seed is 5170441.

| Column | Observations and method | Median at 10,000 turns | Median at 100,000 turns |
| --- | --- | ---: | ---: |
| `count_H` | Tick counts, Hoeffding intervals | 0.48170 | 1.90171 |
| `count_KL` | Tick counts, KL intervals | 1.07075 | 2.33010 |
| `count_contrast` | Tick counts, KL intervals and a count contrast | 2.70165 | 3.14561 |
| `time_KL` | Exact durations, KL intervals | 1.49115 | 2.61898 |
| `time_joint` | Exact durations, KL intervals and a joint statistic | 3.99650 | 5.13038 |

The summary reports all five medians. For `time_joint`, it also reports the 10th and 90th percentiles and the number strictly above 4.8. At 32,768 turns, 188 of 256 limits exceed 4.8. This is the first crossing by the median on this particular grid.

## Panel b · What changes when the clock rate changes?

[Individual streams](figure2b_streams.csv) · [Summaries](figure2b_summary.csv)

A fresh set of 256 streams uses seed 100039. Within each row the nine fixed rates use all 100,000 turns. The `rate_pilot` column gives the lower limit obtained by choosing the rate on 512 pilot turns and using the other 99,488 for inference. The median is 5.413 and 251 limits exceed 4.8. The columns share observations. Selecting the best result after seeing them would require a separate calibration.

## Reproduce and check

With [the pinned Python packages](../../requirements.txt) installed, run `python verify.py --full` for a comparison in temporary storage. To overwrite the four tables with regenerated data, run these commands from the repository root.

```sh
python checks/reproduce.py
python calculations/data/export_tables.py
python checks/reproduce.py
```

The first command checks all 32 rows of summaries against the archived stream data. The exporter reruns both simulations and overwrites the four CSV files. The last command checks the regenerated data. Run `python calculations/sampling.py` to regenerate the figure itself.
