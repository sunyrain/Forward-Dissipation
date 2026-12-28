# A rank change limits precision in sparse forward-passage records

Jiangjie Qiu · 28 December 2026 · Independent research supplement for mathematical review.

[Paper, 16 pages](Sparse-Jumps.pdf) · [LaTeX source](Sparse-Jumps.tex) · [Original passage model](https://doi.org/10.5281/zenodo.25628940)

**The unrestricted squared-risk bound of order `1/(nr)` is false.** Two explicit analytic curves of strictly positive two-state networks have count period one throughout. The forward rate matrix loses rank at one endpoint of each curve. Even given the exact mean gap, unknown retention makes these nearby alternatives statistically hard to distinguish on the entire record. The paper proves matching rates for the two-curve class. OpenAI Codex assisted with derivations, checks, writing and typesetting.

[Companion upper bounds](../two-state/Sparse-Two-State.pdf) · [Estimator assumptions](../two-state/README.md) · [同组工作稿](../README.md)

## 中文研究导读

问题是能否去掉先前单间隔最优率定理中矩阵秩和计数周期在极限附近保持不变的限制。**只要允许正向速率矩阵降秩，答案已经是否定的。** 例子的计数周期始终为一，所有正向、反向及不同状态之间的零计数通道均严格正。网络不会趋于不可约性丧失的边界。

设 $r$ 为已知的小参数，实际保留率为 $r\tau$，其中 $\tau$ 未知。实际跃迁速率取基准速率除以 $r$。每次达到下一个整数最高位时独立决定是否保留，漏记不重置计数器。两条曲线均满足单亲和局部细致平衡，且 $\tau j=8/9$ 对所有参数恒成立。已知真实平均间隔 $9/8$ 也不能消除这组困难。估计目标为亲和度 $\log v$、保留倍率 $\tau$ 或联合向量 $(v,\tau,j)$，其中 $j$ 是基准电流。

### 两种实验的尖锐界

下面是固定的两条紧参数曲线上，任意估计方法可达到的最小最坏情形平方风险的阶。$n$ 是完整观测间隔数。

| 实验 | 平方风险阶 | 固定置信度下达到误差 $\xi$ 的样本量阶 |
| --- | --- | --- |
| 一条连续记录，从保留事件的平稳入口开始 | $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$ | $1/(r\xi^4+r^2\xi^2)$ |
| 每次独立从平稳入口重新抽取一个间隔 | $\min\{1,(nr)^{-1/2},(nr^3)^{-1}\}$ | $1/(r\xi^4+r^3\xi^2)$ |

若失败概率要求为 $\delta\le 1/4$，相应样本量再乘 $\log(1/\delta)$。第 14 页给出风险指数图。

- 在 $n\asymp r^{-3}$ 时，整条连续记录最优平方风险为 $r$ 阶。若统一的 $1/(nr)$ 界成立，此时会得到 $r^2$ 阶，产生矛盾。
- 对包含本例的任意更大两状态紧类，下界继续成立。若同时满足独立补稿 *Sparse forward passages with two hidden states* 定理 2 和 §14 的条件，可合并该稿上界，得到 $n\ge r^{-3}$ 时整类的尖锐率 $1/(nr^2)$。
- 对照实验中的独立单间隔数据来自每次重新抽样。把同一条相关记录打乱顺序是另外一个实验。关于独立实验的下界不能直接用于后者。

### 证明与审读重点

1. §§2–4 给出一张完全显式的参数表。两组不同的秩一基点产生相同的独立间隔序列。沿两条路径打开行列式时，稀疏极限下的归一化单间隔变换在每个正频率上具有相同的一阶导数，目标参数的一阶导数却不同。
2. §§5–6 在 $z=1/2,1/3,1/4$ 处计算三个方向。符号计算在 $\mathbb Q(\sqrt{17})$ 中进行。令 $\sqrt{17}\mapsto 44$ 并模 101 化简后，矩阵行列式为 89。连续记录的上界只用这三个单间隔变换和第一个频率的一个相邻两间隔和变换。
3. §§7–11 证明密度的慢极点与快速衰减余项分解。前一间隔给出的隐藏入口后验与平稳入口之间的偏差受到控制。再对整个观测历史使用相对熵链式法则，得到针对所有估计量的下界，覆盖完整连续记录。
4. §§12–13 给出匹配估计、置信度和风险转折。§14 说明构造路径的代数线索。

### 适用边界

同阶上下界针对这两条显式曲线的并集。参数区间只要求固定且充分小，未计算最大的有效半径，也未给有限样本的最优常数。更大紧类在中间精度区间的最优率、严格满秩时单独改变计数周期的影响、预先校准保留率及计时误差情形均不由本稿解决。两条曲线上的主定理有独立证明，更大两状态类的高精度上界另依赖前述补稿。

## Reproduction

Run from this directory with Python 3. The recorded environment used Python 3.12.10, SymPy 1.14.0, NumPy 1.26.4 and mpmath 1.3.0. Leave Python assertions enabled. The paper builds with pdfLaTeX and TikZ.

```shell
python -B verify_jumps.py
python -B check_trajectories.py
pdflatex -interaction=nonstopmode -halt-on-error Sparse-Jumps.tex
pdflatex -interaction=nonstopmode -halt-on-error Sparse-Jumps.tex
```

- [Exact verification](verify_jumps.py) and [output](verify_jumps.log) cover the generator identities, positive physical rates, the rank change, the time scale, the symbolic derivative on the entire positive-frequency interval, the three-node matrix and the signed cancellation in §14.
- [Independent numerical check](check_trajectories.py) and [output](check_trajectories.log) use physical coordinates, direct nonnegative passage iteration and centred finite differences at 78 decimal digits. The determinant agrees with the exact value to absolute error below $10^{-18}$ in this run.
- The two checks do not certify the analytic density estimates, entropy bounds, compactness arguments or the minimax theorem. Those steps require mathematical review.
