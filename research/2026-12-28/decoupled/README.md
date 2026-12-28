# 解耦极限与二状态正向周转的最优精度

Jiangjie Qiu · 2026 年 12 月 28 日 · 独立英文研究补稿，数学审读待定。OpenAI Codex 协助推导、程序、核算和排版。

[英文稿 PDF](Decoupling.pdf) 和 [LaTeX 源文](Decoupling.tex) 共 55 页。建议先看第 1–4 页的目标、模型和依赖，再读第 43–53 页的物理阈值、统计结论和边界。中段证明解决前稿 *Sharp recovery near a loss of forward rank* 遗留的解耦极限。

## 主张与适用范围

计数过程至多有两个隐藏状态，满足单亲和局部细致平衡。按真实首次越过下一个整数高点的顺序，每次独立以概率 \(r\tau\) 保留。已知 \(r>0\)，未知 \(\tau\)，物理速率为基准速率除以 \(r\)。保留后的时间间隔精确可见。论文第 1 节另给紧性、割边速率、正漂移、平衡权重和亲和参数的统一界。\(r=0\) 只作归一化后的解析极限。

- **定理 1 覆盖整个二状态紧类。** 令 \(A(s)=r^{-1}\mathbb E[\exp(-sY/r)]\)，期望对平稳入口单间隔取。对共同的 \(r\)，有 \(\|\Delta(v,\tau,j)\|^2\le C\max_i|\Delta A(s_i)|\)。可取任意 1025 个互异正节点，也可取 15 个在有理数域上代数独立的正节点。允许模型大小、前向矩阵的秩和计数周期变化。
- **定理 2 给出解耦点的局部分界。** 解耦要求 \(\mathrm{rank}(U)=1\) 且 \(U\mathbf 1,D\mathbf 1\) 各自在状态间为常数。仅在 \((O_{12}+O_{21})/\mathrm{tr}(U)=2/\sqrt v\) 的临界位置，任何留有扰动余量的固定邻域都会遇到最优的 \(1/2\) 次反演。其他解耦点有局部 Lipschitz 反演。这个判别针对解耦点，不排除前稿已知的异端点配对。
- **定理 3 区分两种观察。** 下表为 \(\theta=(v,\tau,j)\) 的极小极大均方风险量阶，适用全包络 \(\epsilon\le1/2,\ R_{\max}>1+\epsilon\)，也适用临界解耦点具有余量的固定邻域。相应的单个目标 \(v,\log v,\tau,j,j\log v\) 也成立。物理电流 \(j/r\) 的均方风险需再除以 \(r^2\)。

| 观察实验 | 均方风险量阶 |
|---|---|
| 平稳起始的连续 \(n\) 个保留间隔 | \(\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}\) |
| 独立重复抽取 \(n\) 个平稳单间隔 | \(\min\{1,(nr)^{-1/2}\}\) |
| 有余量的非临界解耦点的充分小固定邻域，两种实验 | \(\min\{1,(nr)^{-1}\}\) |

上界在任意较小闭子类上仍成立。一般下界依赖给定类中容许的扰动。第 20 节给出亲和固定或只允许一个状态的全包络边界。所有统计量阶针对足够小的正 \(r\) 一致。本文不处理量化计时、任意多个隐藏状态、未知共同标尺 \(r\) 或随样本量收缩的邻域。

## 为什么独立抽样下界提高了

前稿 *A rank change limits precision in sparse forward-passage records* 使用两条固定曲线，其独立抽样风险另有 \((nr^3)^{-1}\) 一项。在本稿的完整参数类中，构造两种候选模型时，可以利用已知的 \(r\) 调整切向量。第 18 节在每个 \(r\) 使整条单间隔变换的一阶导数一致，并保持平衡权重固定。第 19 节再校正 \(\tau j\) 完全相等，控制慢指数项和快衰减余项。路径间距为 \(t\) 时，单间隔相对熵上界为 \(Crt^4\)，连续记录则另有 \(Cnr^2t^2\) 的依赖项。这解释了两种实验的不同，并与固定曲线上的较快独立抽样率相容。将一条相关记录打乱次序，也不能直接视为独立抽样。

## 审读优先级

1. 第 8 节在一个解耦端点与一个未解耦端点比较时，使用同一负频率的两个原像。第 9–10 节比较趋零幅度的加权差分，需要覆盖 \(d_1/d_2\to1\)。
2. 第 11–13 节处理原像在临界点合并。第 12.2 节把正频率误差转给最高极阶，第 13 节排除不同极阶同时抵消。
3. 第 15.3 和 17.2–17.3 节分别处理隐藏质量及小特征值以悬殊速度趋零的两类极限。第二类需保留一个二阶分母位移，单看乘积不能排除。
4. 第 18–19 节核对可实现性、已知 \(r\) 下的切线匹配，以及平稳入口单间隔与完整连续记录的似然界。

前置依赖包括 [What one forward turn can identify，v3](https://doi.org/10.5281/zenodo.25628940)、*Sparse forward passages with two hidden states*、*Stable recovery through a change of count period*、*Sharp recovery near a loss of forward rank* 和上一节所引的统计下界稿。具体引用见论文第 2、5、19 和 22 节。本稿沿用这些工作的解析延拓、有限采样、无解耦端点时的比较及双间隔上界。精确代数核算没有替代这些前置证明或新稿的解析估计。

## 复算

在本目录运行，第一份程序需要 SymPy，第二份只需要 Python 标准库。无需联网或读取外部数据。

```text
python -I -B verify_decoupling.py
python -I -B verify_jets.py
```

- [verify_decoupling.py](verify_decoupling.py) 与 [运行日志](verify_decoupling.log) 共 124 项精确等式检查，含极点系数、角方向、行列式、三组固定权重正速率模型、整条有理函数的一阶匹配和均值校正。
- [verify_jets.py](verify_jets.py) 与 [运行日志](verify_jets.log) 从原始二次行列式和入口投影独立展开，四条有理路径核对 32 个最高极阶系数。又以五条双尺度路径核对至八阶，包含两侧位移几乎一致、极点合并和乘积系数为零而折叠系数为 \(27/32\) 的情形。这些是指定路径上的精确测试。
- 排版可在支持 Latin Modern 的标准 LaTeX 环境中连续执行两次 `pdflatex -interaction=nonstopmode -halt-on-error Decoupling.tex`。交付 PDF 已逐页核看版面。

## English access

The paper and the two verification scripts are in English. The scripts are standalone. The first needs SymPy and the second uses only rational arithmetic from the Python standard library. Theorems 1–3 address exact times under the single-affinity assumptions in Section 1. The manuscript is a working supplement pending independent mathematical review.
