# 计数周期变换下的一致反演

28 December 2026 · Jiangjie Qiu · 独立研究补稿，尚待数学审读。OpenAI Codex 协助推导、核算、写作与排版。

[英文补稿 PDF](Period-Change.pdf) · [LaTeX 源文件](Period-Change.tex) · [核验脚本](verify_period.py) · [复算日志](verify_period.log)

## 结论与研究价值

在至多两个隐藏状态、单亲和局部平衡、正漂移和紧参数包络下，只要求前向速率矩阵的秩在各状态数的候选集合内局部常值。允许计数周期从一变二，允许比较不同周期或秩的模型。保留概率为未知的 \(r\tau\)，设计尺度 \(r\) 已知，实际速率为基准速率除以 \(r\)。无需输入真实均值或保留率。

单间隔平稳拉普拉斯变换的 15 个代数独立正频率值，就给出 \((v,\tau,j)\) 的一致 Lipschitz 反演。也可用 1 到 1025 的整数网格。观察连续 \(n\) 个精确间隔时，三个基准参数的均方误差至多为 \(C\min\{1,(nr)^{-1}\}\)。实际电流为 \(j/r\)，其误差必须换算单位。

这去除了同日工作稿 [Sparse forward passages with two hidden states](../two-state/README.md) 定理 3 中的周期限制。与 [A rank change limits precision in sparse forward-passage records](../rank-change/README.md) 的秩下降反例合看，周期改变本身不会造成该精度损失。此结果未声称每个改变秩的子族都必然降阶。没有给出 15 个频率可安全舍入的显式半径，量化间隔与测量噪声也不在本稿范围内。

## 审读路线

- 第 1–2 节给出假设和结论。通用的续页、有限抽样和极限辨识引用前稿。
- 第 3–6 节证明非齐次交替极限的速率切向可逆性。固定入口分布并对角化平衡矩阵后，用两个极点处理持留率，包括正反速率比例相等与两个总速率相等的情形。
- 第 7–9 节在齐次交替极限中处理一阶消失。利用三个二次单项式与其余参数的加权差，比较非实极点和负实极点。另验负实极点消失的例外方向。
- 第 10 节处理两个极限周期不同的比较。两张续页的变换乘积若在二次阶为常数，其有理延拓在 0 和 1 的值会矛盾。
- 第 11 节将确定性结论转成单条记录的误差上界。最优性只在另有相应下界的子族上成立。

## 复算

Python 3 及 SymPy 即可。无需读写其他项目、联网或访问数据文件。

```text
python -I -B verify_period.py
pdflatex -interaction=nonstopmode -halt-on-error Period-Change.tex
pdflatex -interaction=nonstopmode -halt-on-error Period-Change.tex
```

235 项精确检查通过，包括隐式方程的线性化、无穷远低阶矩、二次系数的两类极点及混合周期的例外公式。另用原矩阵方程的幂级数递推，检查六组非齐次有理速率在两种保留设置下的入口约束和前六项系数均有满秩雅可比。计算不替代解析延拓与紧性论证。

## English summary

This supplement removes local constancy of the count period from the two-state one-gap Lipschitz estimate. Local constancy of the forward rank is retained. In particular, approaching alternation within any compact full-rank family preserves squared risk of order at most \(1/(nr)\) for the three base parameters. The result uses exact durations and a known scale with unknown retention multiplier. The two companion manuscripts are cited in the paper. The symbolic checks are self-contained and use no external data. The underlying positive-retention model is described in [What one forward turn can identify, v3](https://doi.org/10.5281/zenodo.25628940).
