# Exact checks for five conditional laws

[Equal periods and the zero form](../Five-Conditional-Laws.pdf) · [Unequal periods](../Unequal-Five-Laws.pdf) · [The adjacency graph](../Five-Law-Graphs.pdf) · [Beyond adjacency](../Beyond-Adjacency.pdf)

These calculations check particular steps in the four drafts. The model is a finite single-affinity jump network with one landing per count residue. The observation is the exact stationary joint law of consecutive record durations. The alphabet contains at most five distinct conditional one-turn laws across both networks. No numerical rates are fitted.

## Reproduce

From this directory, use Python 3.9 or later with assertions enabled.

```sh
python3 -B ../check_five_conditional.py
python3 -B check_arithmetic.py
python3 -B graphs.py
python3 -B isolated.py
python3 -B certify.py
python3 -B phases.py
python3 -B extension.py
python3 -B aligned.py
```

The ordinary `verify.py --full` at the repository root runs these eight commands. To regenerate the saved first-pass results as well, run

```sh
python3 -B certify.py --rebuild --jobs 6
python3 -B extension.py --rebuild --jobs 6
python3 -B aligned.py --rebuild
```

The first two rebuilds compile [screen.cpp](screen.cpp) and, for the second command, [partitions.cpp](partitions.cpp) in a temporary directory. The third compiles [aligned.cpp](aligned.cpp). The default is clang++ with C++17, POSIX threads, 128-bit integers and the 16-byte vector extension. Use `CXX` for a compatible alternative. For the 26 supporting Lean declarations see [FiveConditionalLaws.lean](../FiveConditionalLaws.lean) and the [research audit](../audit_lean.py).

## What each check covers

- [check_arithmetic.py](check_arithmetic.py) tests degree bounds, small multiplicities, the exceptional digit at five, the threefold expansion and parity arguments on finite inputs.
- [graphs.py](graphs.py) enumerates the directed adjacency graphs with five vertices under the flag rank bounds. It checks the graph reduction in Sections 2–4 for all lengths where the periodic exception is absent. See the [graph counts](checks/graphs.txt).
- [isolated.py](isolated.py) checks the three-phase exception for periods 15 and 12, then regenerates every projected ternary word in the isolated-pair branch for 15 against 9, 10, 12 and 14. Exact linear elimination identifies forced equalities of the remaining three letters. It enumerates all partitions compatible with them before applying the plane test. See the [isolated-pair counts](checks/isolated.txt).
- [certify.py](certify.py) checks [orbit counts](checks/counts.tsv) and the saved inputs for the second pass. The four columns give the lengths, number of representative pairs and number passed to Python. The two lengths also specify the compressed file name. Each decompressed row gives the two cyclic words separated by a tab. The full replay compares the raw rows byte for byte and prints the [verification record](checks/verification.txt).
- [phases.py](phases.py) classifies 465 directed graphs at distance two and compares primitive ternary lists at 20 compressed period pairs through 12. The checks on marker placements and inequalities through 500 are illustrations of the general proof. See the [phase record](checks/phases.txt).
- [extension.py](extension.py) generates the scalar projections for the eight new pairs, checks their observed template pattern and counts the partitions after exact elimination. It independently counts star representatives and checks both sets of saved survivors by the real plane test. The rebuild compares the decompressed tables byte for byte. The optional slower `--all-partitions` runs the Python plane test on every partition with at least four changing frequencies, bypassing the C++ rejections for this branch.
- [aligned.py](aligned.py) checks the [aligned counts](checks/aligned.txt) against the number of partitions into three nonempty classes. The six columns give the two compressed lengths, the count outside phase zero, survivors there, the phase-zero count and its survivors. Rebuilding runs both integer searches on all 72 length pairs through 20. The ordinary command also regenerates the 50 isolated-pair projections for the remaining comparisons at 20 and checks their common templates.

## Reading the counts

The unequal-period draft uses 18 rows through 14, totaling 108,235,089,864 representative pairs. The three rows at 14 are cross-checks after the parity reduction. The graph draft adds four **star** rows at 15, totaling 73,152,825 representative pairs. For a star the center has name zero. Nonzero sites form an independent set on the cycle. Burnside counting with this restriction is independent of the C++ word generator. The isolated-pair branch is counted separately.

The [extension table](checks/extension.tsv) has six columns giving the two lengths, star representatives, retained stars, partitions of the three collinear letters and retained partitions. For 16 and 18 the two totals are 8,859,943,612 representatives and 1,637,936 partitions. The saved files use `p-r.tsv.gz` for stars and `prjp-r.tsv.gz` for partitions, with the lengths substituted for `p` and `r`. Each row gives the two words separated by a tab. The [rebuild record](checks/extension.txt) includes the projection counts by compressed length and the reasons for excluding all 55,468 retained stars and 20,431 retained partitions.

A nonzero determinant modulo 65,536 proves that the integer determinant is nonzero. A zero residue retains the pair for further tests. Python rebuilds the lag forms from the surviving words and checks possible real planes by integer arithmetic. It reports an error for any undecided case. These procedures impose no grid on the real coordinates. The orbit counts check the totals only. The code does not verify the analytic passage from networks to the tensor comparison or formalize the entire proofs.
