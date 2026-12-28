# 前向速率矩阵降秩时的精度与例外配对

28 December 2026 · Jiangjie Qiu · 研究补稿，独立数学审读待定。OpenAI Codex 协助推导、核算、写作与排版。

[English paper](Rank-Contact.pdf) · [LaTeX source](Rank-Contact.tex) · [Exact checks](verify_contact.py) · [Run log](verify_contact.log)

## 研究结论

仍用单亲和局部平衡、漂移及连通性有统一正下界、物理速率为基准速率除以已知尺度 r、独立保留概率为未知的 rτ、精确计时的二状态模型。允许候选模型采用一或两个隐藏状态，允许任意改变秩与计数周期。

**定理 1 仍排除一类极限。** 在紧候选集中，不允许两状态模型同时满足前向矩阵秩一、前向总速率与状态无关、后向总速率也与状态无关。其余情形下，15 个代数独立正频率的单间隔平稳变换值给出对 (v,τ,j) 的一致 1/2-Hölder 反演。也可改用 1 至 1025 的整数频率。

**定理 2 识别了何时还能达到 Lipschitz 精度。** 除第 10 节公式 (18) 给出的特定两端点配对外，沿秩变化仍能得到 Lipschitz 反演。此结论覆盖幂零前向矩阵。例外配对给出的困难确实可以发生。第 14.3–14.4 节对每一型给出严格正速率实现并构造一阶接触。在允许这些扰动的模型邻域内，1/2 指数不能提高。

对一条连续 n 个完整观测间隔的记录，结合此前双间隔定理，定理 1 对三个基准参数的均方误差上界为

\[
 C\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}.
\]

在含 *A rank change limits precision in sparse forward-passage records* 两条曲线的上述紧类上，这也是最优阶。定理 2 的较小子类可用单间隔达到上界 C/(nr)。包含所有解耦秩一极限的全包络尚未由本稿证明。固定真实保留率、仪器舍入和测量误差属于其他观测模型。

## 建议审读顺序

1. 第 2–4 节列明外部依赖、谱分支及入口定向坐标。非仿射条件为 mt ≠ λ。t 为前向矩阵的迹，m 为内态松弛率，λ 由折叠行列式给出。
2. 第 5–8 节的关键是物理速率非负的用途、五列多项式行列式分解及重合极点。仅有相似变换后的平衡等式不足以代替物理可实现性。
3. 第 9–11 节将仿射律的一阶比较缩至一个例外类型。第 12–13 节证明二阶的双极点无法同时消去，因而原反例允许任意加速度仍不能贴合至二阶。
4. 第 14 节处理不同秩、不同周期、不同状态数。第 14.3–14.4 节反向构造每类例外配对。第 15–16 节区分统计结论、依赖和未覆盖端点。

## 复算

仅使用 Python 3、SymPy 与常规 LaTeX 工具。核验脚本不读入其他项目或网络文件。

```text
python -I -B verify_contact.py
pdflatex -interaction=nonstopmode -halt-on-error Rank-Contact.tex
pdflatex -interaction=nonstopmode -halt-on-error Rank-Contact.tex
```

已在 Python 3.12.10、SymPy 1.14.0 上通过 58 项精确代数检查，包括两个 h 值的整条有理函数匹配。脚本不替代对解析延拓、紧性与统计下界的论证审查。

## English summary

On closed two-state subfamilies excluding only the simultaneous conditions in (2), the scaled one-gap transform gives a uniform inverse with exponent 1/2. A single explicit geometry of rank-one pairs in (18) accounts for all possible losses of Lipschitz stability on those families. The paper gives positive-rate realizations, proves a second-order obstruction and includes comparisons between limiting periods. It uses the earlier passage, continuation and statistical results identified in the paper. The isolated case left open concerns loss of rank together with complete decoupling. The positive-retention model is described in [What one forward turn can identify, v3](https://doi.org/10.5281/zenodo.25628940).
