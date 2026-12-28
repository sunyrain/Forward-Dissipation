# 两个局部易识别的模型族，合并后出现 2/3 次反演

Jiangjie Qiu · 2026 年 12 月 28 日 · 英文独立补稿，数学审读待定。OpenAI Codex 协助推导、代码、核算和排版。

[论文 PDF](Mixed-Limits.pdf) · [LaTeX 源文](Mixed-Limits.tex) · [精确核算](verify_mixed.py) · [日志](verify_mixed.log)

## 结论

两种不同的二状态网络可以有完全相同的平稳单间隔律。第一种具有隐藏状态依赖，第二种的计数与隐藏坐标解耦。选择论文第 3 节的一对端点，各自在充分小的固定邻域中，目标 \((v,\tau,j)\) 可由有限个单间隔变换值 Lipschitz 反演。将这两个邻域合在一起允许跨模型比较，最优反演指数变成 **2/3**。

全局上，若紧类不含临界解耦点，也不含 *Sharp recovery near a loss of forward rank* 中原有的例外配对，单间隔变换误差 \(\eta\) 给出 \(\|\Delta(v,\tau,j)\|\le C\eta^{2/3}\)。再排除本文的混合配对，可提高至 Lipschitz。该结论给出明确的充分条件和可达例子，并未声称任意闭子集都只有三种最优指数。

## 统计代价

按平稳入口、连续时间、精确计时、至多两个隐藏状态、单亲和局部细致平衡的模型，独立保留率为 \(r\tau\)，已知共同尺度 \(r\)，未知 \(\tau\)。基准速率除以 \(r\) 得物理速率。正速率和指定约束留有扰动余量时，在上述固定邻域上得到以下极小极大均方风险量阶。

| 候选集合 | 连续 \(n\) 个保留间隔 | 独立重复抽取 \(n\) 个平稳间隔 |
|---|---|---|
| 只允许各自一个邻域 | \(\min\{1,(nr)^{-1}\}\) | \(\min\{1,(nr)^{-1}\}\) |
| 两个邻域的并集 | \(\min\{1,(nr)^{-2/3},(nr^2)^{-1}\}\) | \(\min\{1,(nr)^{-2/3}\}\) |

这里的独立抽样指每次重新从平稳入口采样。称为电流的量是基准电流 \(j\)，物理电流为 \(j/r\)。连续记录相对独立抽样开始改善的尺度为 \(n\) 与 \(r^{-4}\) 同阶。以上针对充分小的正 \(r\)，不处理未知共同标尺、计时量化或收缩邻域。

## 关键证明与审读点

- 第 4 节从 [解耦稿](../Decoupled/Decoupling.pdf) 的第 8 节提取更强的余项尺度。这里只需该稿在非临界位置的比较，不依赖第 11–17 节处理临界点的高阶消去。
- 第 6–7 节构造确切的物理速率路径。两侧目标相距 \(t^2\) 量级，整条单间隔变换的常数、一次和二次系数相等，三次项无法继续消去。端点可以固定平衡权重且全部物理速率严格为正。
- 第 8–9 节保持 \(\tau j\) 完全相同。解耦侧的状态更新和下一次条件密度各多出一个小因子。完整记录的相对熵至多 \(Cn(rt^6+r^2t^4)\)，因此下界适用于所有统计量。
- 除解耦稿外，前置依赖包括 *Sparse forward passages with two hidden states*、*A rank change limits precision in sparse forward-passage records* 和 *Sharp recovery near a loss of forward rank*。引用范围见第 12 节。

## 复算

需要 Python 和 SymPy。无需联网或读取任何项目数据。

```text
python -I -B verify_mixed.py
```

脚本对三组有理参数检验正速率、整条有理函数的二阶匹配和均值校正，再由原始二次行列式、入口投影独立算到三阶。每组四个正频率及其返回支，共 24 项三阶核验全部通过。这些代数测试不覆盖解析延拓、余项一致性和条件似然估计。论文 PDF 经两遍 pdfLaTeX 编译并逐页核看，未收到独立数学审稿结论。

The English paper and its exact verification script are self-contained for reproduction. Mathematical dependencies are listed in Section 12. The two-thirds rate applies to the specified union of two fixed neighborhoods with the perturbations of Theorem 2.
