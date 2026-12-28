# Sparse forward passages with two hidden states

Jiangjie Qiu · 28 December 2026 · Independent working supplement for mathematical review.

[Paper, 24 pages](Sparse-Two-State.pdf) · [LaTeX source](Sparse-Two-State.tex) · [Underlying passage theorem, v3](https://doi.org/10.5281/zenodo.25628940)

This supplement studies exact times between independently retained forward passages, with unknown retention. The two-state results use 15 one-gap transforms or 15 transforms of pairs of adjacent gaps. On compact two-state families with locally constant forward-matrix rank and count period the one-gap squared risk is at most a constant times `min(1,1/(nr))`. Section 15 gives matching lower bounds for classes containing the stated subfamilies. Without local constancy, the full precision dependence remains open. OpenAI Codex assisted with derivations, checks, writing and typesetting.

[Related results on timing](../Timing-Resolution.pdf) · [Finite measurements](../Finite-Networks.pdf) · [General stability bound](../Lipschitz-Recovery.pdf) · [本组工作稿](../README.md)

**Follow-up.** The [rank-change paper](../rank-change/Sparse-Jumps.pdf) proves that $C/(nr)$ cannot hold on every compact class and gives a matching lower bound for the two-gap result at $n\ge r^{-3}$ on classes containing its two curves. [中文导读](../rank-change/README.md)

## 中文导读

研究目标是从同一条稀疏记录恢复亲和度、保留概率和电流。每次达到新整数最高位都以概率 $r\tau$ 独立保留，漏记不会使过程重置。$r>0$ 是已知设计尺度，$\tau$ 未知。实际速率为基准速率除以 $r$，电流为 $j/r$，亲和度为 $\log v$。论文界定的风险针对 $(v,\tau,j)$。物理电流的平方误差需再乘以 $r^{-2}$。没有把样本均值当作已知时间单位。

文中 $n$ 表示连续观测到的完整间隔数。固定正节点下，单间隔量是 $r^{-1}\mathbb E\exp(-sY_1/r)$，双间隔量是 $r^{-2}\mathbb E\exp(-(sY_1+tY_2)/r)$。两个频率允许分别选择。理论拟合对象使用保留事件的平稳入口分布，单条记录的风险界允许从任一隐藏状态的保留事件开始。

| 适用范围 | 15 个测量值 | 平方风险上界，另有常数上界 | 证明位置 |
| --- | --- | --- | --- |
| 至多两状态，含秩或周期变化的极限 | 单间隔 | $C(nr)^{-1/D}$，$D=2^{2340}$ | 定理 1，§§3–5、14 |
| 同一全类 | 两个相邻间隔的联合变换 | $C/(nr^2)$ | 定理 2，§§6–14 |
| 每一固定状态数的紧类上，正向矩阵秩和计数周期局部常值 | 单间隔 | $C/(nr)$ | 定理 3，§16–16.4 与 §14 |

- 第一行只适合证明固定精度的样本量阶数。巨大指数没有实用精度含义。对包含 §15 对照族的类，固定小精度下所需样本量与 $1/r$ 同阶。
- 第三行允许两个候选来自不同的秩、周期与状态数。条件排除了沿候选序列逼近时秩或周期在极限点改变。含 §15 对照路径时，第三行与全记录下界同阶。
- 双间隔定理还覆盖状态数上界 $M$ 任意固定、所有极限网络计数周期均为一的紧类，测量数改成 $2M^2+2M+3$。定理 3 的任意有限状态特例另需每个模型满足秩一或正反向行和各自恒定。
- 模型要求单亲和局部细致平衡，统一正漂移，各非空真子集有统一正的向外跃迁率下界，且速率和权重满足 §1 的紧性约束。结论适用于精确间隔。固定刻度取整、计时误差和任意时钟起点均不在本稿内。
- 解析延拓只用于证明。设计取样在实正频率进行。§2 给出显式代数独立节点，未给可靠的舍入半径或高效求解器。结论不恢复整个隐藏网络。

## 建议优先审读

1. §§7–9 用共同移动极点从双间隔量控制单间隔，并在周期变化时区分只交换主根和两对根同时交换的路径。
2. §§11–12.1 从混合高频系数处理交替极限，尤其核对行和趋于恒定时的吸收估计和两个极限周期不同时的返回矩阵。
3. §§16.2–16.4 用公共路径比较两解析分支的标量极限。交替和非交替候选之间的误差界最终归结为一个三阶行列式。
4. §15 的统计下界来自齐次计数过程。它适用于含该子族的全记录实验，尚未证明全类在精度和保留比例同时趋零时必须付出第二个 $1/r$ 因子。

## Reproduction

Run from this directory with Python 3, SymPy and NumPy. The recorded environment used Python 3.12.10, SymPy 1.14.0 and NumPy 1.26.4. Both scripts use assertions. Keep Python optimizations disabled. The recorded numerical log was reproduced with `OPENBLAS_NUM_THREADS=1`. Parallel linear algebra can change the last digits.

```shell
python -B verify_identities.py
python -B check_circuits.py
pdflatex -interaction=nonstopmode -halt-on-error Sparse-Two-State.tex
pdflatex -interaction=nonstopmode -halt-on-error Sparse-Two-State.tex
```

- [Exact checks](verify_identities.py) and [recorded output](verify_identities.log) cover polynomial identities, rational balanced examples, the two exceptional zero coefficients and the determinant in §16.4.
- [Numerical continuation](check_circuits.py) and [recorded output](check_circuits.log) follow the original matrix quadratic along nine paths. These include singular entrance laws, a three-state example with repeated interior eigenvalues, exact alternation and two loops around a nearby period-one example. The printed error reports the largest tested value or slope discrepancy. For a full switch it checks only the physical slope and separately checks the downward-kernel inverse. Last digits vary with linear algebra libraries.
- Both checks are standalone. They test finite calculations and examples. Analytic continuation, compactness, the effective inequality and the statistical arguments still need mathematical review.
