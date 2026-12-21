# Exact checks for five conditional laws

[Equal periods and the zero form](../Five-Conditional-Laws.pdf) · [Unequal periods](../Unequal-Five-Laws.pdf) · [The adjacency graph](../Five-Law-Graphs.pdf)

These calculations check particular steps in the three drafts. The model is a finite single-affinity jump network with one landing per count residue. The observation is the exact stationary joint law of consecutive record durations. The alphabet contains at most five distinct conditional one-turn laws across both networks. No numerical rates are fitted.

## Reproduce

From this directory, use Python 3.9 or later with assertions enabled.

```sh
python3 -B ../check_five_conditional.py
python3 -B check_arithmetic.py
python3 -B graphs.py
python3 -B isolated.py
python3 -B certify.py
python3 -B certify.py --rebuild --jobs 6
```

Only the last command needs a compiler. It compiles [screen.cpp](screen.cpp) in a temporary directory and replays the entire first pass. The default is clang++ with C++17, POSIX threads, 128-bit integers and the 16-byte vector extension. Use `CXX` for a compatible alternative. The ordinary `verify.py --full` at the repository root runs the first five commands. For the 26 supporting Lean declarations see [FiveConditionalLaws.lean](../FiveConditionalLaws.lean) and the [research audit](../audit_lean.py).

## What each check covers

- [check_arithmetic.py](check_arithmetic.py) tests degree bounds, small multiplicities, the exceptional digit at five, the threefold expansion and parity arguments on finite inputs.
- [graphs.py](graphs.py) enumerates the directed adjacency graphs with five vertices under the flag rank bounds. It checks the graph reduction in Sections 2–4 for all lengths where the periodic exception is absent. See the [graph counts](checks/graphs.txt).
- [isolated.py](isolated.py) checks the three-phase exception for periods 15 and 12, then regenerates every projected ternary word in the isolated-pair branch for 15 against 9, 10, 12 and 14. Exact linear elimination identifies forced equalities of the remaining three letters. It enumerates all partitions compatible with them before applying the plane test. See the [isolated-pair counts](checks/isolated.txt).
- [certify.py](certify.py) checks [orbit counts](checks/counts.tsv) and the saved inputs for the second pass. The four columns give the lengths, number of representative pairs and number passed to Python. The two lengths also specify the compressed file name. Each decompressed row gives the two cyclic words separated by a tab. The full replay compares the raw rows byte for byte and prints the [verification record](checks/verification.txt).

## Reading the counts

The unequal-period draft uses 18 rows through 14, totaling 108,235,089,864 representative pairs. The three rows at 14 are cross-checks after the parity reduction. The graph draft adds four **star** rows at 15, totaling 73,152,825 representative pairs. For a star the center has name zero. Nonzero sites form an independent set on the cycle. Burnside counting with this restriction is independent of the C++ word generator. The isolated-pair branch is counted separately.

A nonzero determinant modulo 65,536 proves that the integer determinant is nonzero. A zero residue retains the pair for further tests. Python rebuilds the lag forms from the surviving words and checks possible real planes by integer arithmetic. It reports an error for any undecided case. These procedures impose no grid on the real coordinates. The orbit counts check the totals only. The code does not verify the analytic passage from networks to the tensor comparison or formalize the entire proofs.
