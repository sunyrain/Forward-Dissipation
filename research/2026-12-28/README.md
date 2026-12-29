# 正向周转的计时分辨率与可辨识性

> 阅读退耦稿时请一同核对 [12 月 29 日第 7–8 节公式更正](../2026-12-29/rank-two/Elimination-Correction.pdf)。另见 [实际秩至多二时覆盖同质极限的独立证明](../2026-12-29/rank-two/README.md)。

**Jiangjie Qiu，2026 年 12 月 28 日，独立研究工作稿，数学审读待定。** OpenAI Codex 协助推导、复算、撰文与排版。原作 [What one forward turn can identify，v3](https://doi.org/10.5281/zenodo.25628940) 研究给定精确分布后能识别什么。本组工作稿接着问，只有一条有限记录、会漏记且计时有误差时，需要多少观测才能可靠地区分候选模型。这里没有修改原作。

| 阅读入口 | 主要问题 | 核心结果 |
| --- | --- | --- |
| [Timing-Resolution.pdf](Timing-Resolution.pdf) · [源码](Timing-Resolution.tex) | 单个物理状态，稀疏保留与计时误差 | 匹配的风险上下界，独立分箱的逆函数公式，共享时钟与真实时间戳的全记录下界 |
| [Finite-Networks.pdf](Finite-Networks.pdf) · [源码](Finite-Networks.tex) | 有限隐状态，状态数只有上界 | 一组显式有限统计量，同时识别亲和力、保留率和净流。紧参数族上给出多项式样本量上界 |
| [Lipschitz-Recovery.pdf](Lipschitz-Recovery.pdf) · [源文](Lipschitz-Recovery.tex) · [详细说明](STABILITY.md) | 有限状态，在可控误差下恢复三个目标 | 通过两个零点及导数给出稳定反演，精确计时和已知加性误差下均得到显式样本量幂次 |
| [Clock-Offsets.pdf](Clock-Offsets.pdf) · [源文](Clock-Offsets.tex) · [偏移方案说明](OFFSETS.md) | 有限偏移档数和标签存储 | 给出两种可编程设置和随机偏移下一位标签的误差阶，适用条件分别列明 |
| [Sparse-Two-State.pdf](two-state/Sparse-Two-State.pdf) · [源文](two-state/Sparse-Two-State.tex) · [两状态导读](two-state/README.md) | 至多两状态，精确计时，保留概率未知 | 15 个相邻双间隔测量给出 $C/(nr^2)$ 平方风险上界。正向矩阵秩和计数周期局部常值时，15 个单间隔测量给出 $C/(nr)$ |
| [Sparse-Jumps.pdf](rank-change/Sparse-Jumps.pdf) · [源文](rank-change/Sparse-Jumps.tex) · [降秩例导读](rank-change/README.md) | 最优精度受什么限制 | 计数周期恒为一的严格正网络也会降秩。对含此例的两状态紧类，$n\ge r^{-3}$ 时平方风险最优阶是 $1/(nr^2)$ |
| [Period-Change.pdf](period-change/Period-Change.pdf) · [源文](period-change/Period-Change.tex) · [周期变换导读](period-change/README.md) | 计数周期改变时的精度 | 对所述紧类，正向矩阵秩局部常值已足够。15 个代数独立的单间隔频率或 1 到 1025 的整数网格给出 $C/(nr)$ 平方风险上界 |
| [Rank-Contact.pdf](rank-contact/Rank-Contact.pdf) · [源文](rank-contact/Rank-Contact.tex) · [导读与复算](rank-contact/README.md) | 允许秩与周期同时改变 | 排除双状态秩一且两种计数行和均与状态无关的极限后，单间隔反演有 $1/2$ 阶 Hölder 界。在含两条示例曲线的这类紧族上，连续间隔的最优平方风险阶为 $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$ |
| [Decoupling.pdf](decoupled/Decoupling.pdf) · [源文](decoupled/Decoupling.tex) · [中文导读与复算](decoupled/README.md) | 补齐上述双状态解耦极限 | 至多两状态单间隔反演有统一 $1/2$ 阶 Hölder 界。定理 3 的全参数族中，连续记录最优平方风险阶为 $\min\{1,(nr)^{-1/2},(nr^2)^{-1}\}$，独立重启为 $\min\{1,(nr)^{-1/2}\}$ |
| [Mixed-Limits.pdf](mixed/Mixed-Limits.pdf) · [源文](mixed/Mixed-Limits.tex) · [中文导读与复算](mixed/README.md) | 两个局部稳定模型族能否合并 | 分别有 Lipschitz 反演的两个指定邻域，合并后最优指数恰为 $2/3$。连续记录的最优平方风险阶为 $\min\{1,(nr)^{-2/3},(nr^2)^{-1}\}$ |
| [Period-Blocks.pdf](cycles/Period-Blocks.pdf) · [源文](cycles/Period-Blocks.tex) · [中文导读与复算](cycles/README.md) | 多状态模型的连续观测长度 | 计数周期含极限至多 $D$，未校准时长度 $2D$ 足够，已校准时 $2D-1$ 足够。固定周期 $d$ 时分别降至 $d+1,d$，若再有 $\operatorname{rank}U=d$，两者均为 $d$ |
| [General-Periods.pdf](general-periods/General-Periods.pdf) · [源文](general-periods/General-Periods.tex) · [中文导读与复算](general-periods/README.md) | 跨周期的统一上界 | 至多 $M$ 状态、保留参数未知，正向矩阵始终可逆时 $L=M$ 足够。允许奇异矩阵时，对 $M\ge4$ 有 $L=2M-2$ |
| [Two-Gaps.pdf](rings/Two-Gaps.pdf) · [源文](rings/Two-Gaps.tex) · [中文导读与复算](rings/README.md) | 任意大小的泛型有向环 | 每个固定 $m\ge2$ 的合格紧基准集都有全模型邻域，使两间隔 Lipschitz 反演成立，允许周期由 $m$ 降为一 |
| [Three-Gaps.pdf](three-gaps/Three-Gaps.pdf) · [源文](three-gaps/Three-Gaps.tex) · [中文导读与复算](three-gaps/README.md) | 秩与周期可同时跳变 | 两侧张成条件下三间隔足够。含至少一条正向边，且正向边与零计数边组成强连通图时，条件在固定支撑上泛型成立 |
| [Phase-Localization.pdf](localization/Phase-Localization.pdf) · [源文](localization/Phase-Localization.tex) · [中文导读与复算](localization/README.md) | 少数相位含多个状态 | 至少有一个单状态相位，有相内速率总量差异，额外 $q$ 个状态集中在 $b$ 个连续相位时，$L=2q+10b+11$ 足够。正向块均秩一时降至 $2q+2b+13$ |
| [Phase-Windows.pdf](phase-windows/Phase-Windows.pdf) · [源文](phase-windows/Phase-Windows.tex) · [中文导读与复算](phase-windows/README.md) | 相内总量一致的可聚合基准 | 相位速率表最小周期为 $d$，局部标记种数固定时 $L=O(q+\log d)$。速率表有更短周期时另有公式 |
| [相邻间隔与自适应记录](embedding/README.md) | 两状态临界族与精确嵌入，$N$ 次读数、$A$ 对相邻 | 固定日程的风险项 $(Ar^2)^{-1}$ 自适应时改为 $[r\min\{A,Nr\}]^{-1}$，与单间隔界和常数界取小 |
| [未知粗时钟的校准](calibration/README.md) | 单状态、各间隔独立高斯误差、有限参考样本 | 固定正误差宽度且无参考样本时，均值、保留参数、偏置和方差均未知需要 $r^{-8}$ 阶读数，给定真均值为 $r^{-6}$ 阶 |
| [未知高斯时钟的谱反射](spectral-clock/README.md) | 至多 $M$ 状态的单亲和力网络，每个间隔独立测量 | 无参考样本也能分离未知偏置与方差，给出粗时钟下的多项式上界。时钟精度与 $r$ 同阶时，两状态全类用相邻双间隔得到 $C\min\{1,(nr^2)^{-1}\}$ 风险上界 |
| [零直接首达系数下的计时偏置](hidden-offset/README.md) | 两状态全类的单间隔反演，临界点附近的局部风险 | 固定正方差下，保留有符号读数，对极低值追加下一段，稀疏相邻预算下获得对数增益。强制零方差时可从端点估计偏置 |
| [趋零计时噪声与固定采样](vanishing-scatter/README.md) | 两状态临界点附近，已知或未知噪声，任意固定采样和校准量 | 单次漏读后的两次读数仍可提供二阶信息。连续漏读两次以上的间隔不再改变最优平方风险的量级 |
| [自适应追加与硬预算](adaptive-precision/README.md) | 仅据过去读数决定下一段，噪声与可追加比例可同时趋零 | 给出匹配风险上下界。某些参数下自适应可比最佳固定采样节省一个幂次因子。无外部随机数或只限期望预算时同阶 |
| [任意正三环](three-rings/README.md) | 包括同质环、闭谱隙及其周围破周期扰动 | 两间隔足以稳定反演，三状态情形可用 27 个频率对 |
| [One-Fewer.pdf](one-fewer/One-Fewer.pdf) · [中文与复算](one-fewer/README.md) | 精确计时，状态数上界 $M\ge3$ | 不限秩和计数周期，长度 $2M-3$ 足以稳定反演，未断言最短 |
| [Nilpotent-Pairs.pdf](nilpotent-pairs/Nilpotent-Pairs.pdf) · [中文与复算](nilpotent-pairs/README.md) | 三状态计数周期二，正向矩阵幂零 | 与周期一和三环合并的任意紧参考集附近，两间隔足够，允许附近升秩或改变周期 |
| [Two-Phases.pdf](two-phases/Two-Phases.pdf) · [中文与复算](two-phases/README.md) | 三状态周期二，正向有环且核方向耦合 | 上一行的两间隔结论延伸至这类紧参考集。给出两组速率不同且无法通过重编号互换的模型，全部间隔记录同律，基准耗散均为 $(8/17)\log 2$ |
| [Collapsed-Phases.pdf](collapsed/Collapsed-Phases.pdf) · [中文与复算](collapsed/README.md) | 两相退耦极限且 $ad\ne b\beta$ | 待审读的候选扩展，含相应真正两态极限，允许邻域内升秩。等号分支仍未纳入混合类统一结论 |

## 同样的刻度，计时方式能改变样本量的数量级

先看第一稿第 4 页。固定同一对候选模型、同一刻度 $\delta=0.05$，要求两类错误概率各自不超过 $10\%$。表中 $n$ 指记录到的完整间隔数。

| 仪器记录 | 界的方向 | $n$ |
| --- | --- | ---: |
| 每次重新计时，仅记间隔向下取整的整数格数 | 任何检验均需要 | $>3.89\times10^{89}$ |
| 同一个时钟读累计时间戳，保留同格事件 | 只统计相邻读数相同的比例就足够 | $322\,942\,371\,272\,348$ |
| 每个间隔单独加均匀随机偏移，保留偏移和格数 | 只统计极早读数的比例就足够 | $153\,615\,360\,342$ |

第一行必要值超过第二行充分值的 $10^{75}$ 倍。这个倍数**只针对给出的两个简单假设**，第二行数值使用均匀的隐初相。三行都由 [有理数核验](verify_finite.py) 支持，复算输出在 [核验日志](verify_finite.log)。这一比较没有借助渐近式来外推有限样本常数。

两个候选取 $r=10^{-4}$、$a=1/2$、$\kappa=1$ 和 $\tau=1,2$。它们的正反速率比有明显区别，两个真实均值却只相差约 $5\times10^{-9}$。等待时间密度都分为同一个慢指数项和总质量相等的快项。若从零重新计时，几乎整个快项都落在第一格，剩下的差异指数小。共享时钟会将其中一些相邻事件放在不同时钟格，保留下快项一阶矩的信息。保存独立的均匀偏移还可以直接检查极短间隔。

## 单状态的模型和结论

从一个已保留的历史新高开始，每首次到达下一个整数新高才有一次保留机会。各次以概率 $\eta$ 独立保留，漏掉后过程继续，途中倒退都计入用时。假设跳跃计数为 $+1,-1$，正反通道速率分别为 $u,d$。令

$$
 q=d/u,\quad A=-\log q,\quad \mu=1/[\eta(u-d)],\quad \dot S=A/(\eta\mu).
$$

$A$ 是亲和力，$\mu$ 是一个可见完整间隔的真实均值，$\dot S$ 为取玻尔兹曼常数为一时的熵产生率。分析使用已知的稀疏量级 $r$，$\eta=r\tau$。固定外部时间单位，令 $h=1-r\tau$、$\lambda=1/(1+rah)$，取

$$
 q=\frac{ah^2}{\tau+ah},\qquad \mu=\lambda/\kappa .
$$

$a,\tau,\kappa$ 各自属于一个固定、有正长度且远离零的闭区间。已知保留率时固定 $\tau$。已知真实均值为一时令 $\kappa=\lambda$。未知均值时让 $\kappa$ 独立变化，同时估计慢速率。两种情形都不要求预先给出 $u,d$。**把取整数据除以样本均值不会自动得到真实均值为一的实验**。不同真实均值产生的分箱分布可能几乎无法区分。

令 $b=\delta/r$，$\delta$ 是在上述时间单位下已知的噪声尺度或刻度。对足够小的 $r,\delta$，第一稿表中的亲和力最坏均方误差有阶

$$
 \inf_{\widehat A}\sup \mathbb E|\widehat A-A|^2
 \asymp \min\{1,1/(n\mathcal I)\}.
$$

常数可依赖紧区间及已知噪声形状，对 $n,r,\delta$ 和给定的 $\tau$ 一致。两种均值条件都可用下表。熵产生率的相对平方误差同阶，保留率未知时 $\tau$ 的平方误差亦同阶。

| 记录 | 已知 $\eta$ 的 $\mathcal I$ | 未知 $\eta$ 的 $\mathcal I$ |
| --- | ---: | ---: |
| 完整精确间隔 | $r$ | $r$ |
| 间隔上叠加独立高斯误差 | $r/(1+b)$ | $r/(1+b)^3$ |
| 各个实际时间戳上叠加独立高斯误差 | $r/(1+b)$ | $r/(1+b)^3$ |
| 共用一个数字时钟并保留同格事件 | $r/(1+b)$ | $r/(1+b)^3$ |
| 间隔上叠加独立均匀误差，宽度 $\delta$ | $r[1+\log(1+b)]/(1+b)$ | $r/(1+b)$ |

对于独立单侧 Gamma 误差，形状为 $\gamma>0$，尺度为 $\delta$。已知 $\eta$ 取 $p=1$，未知取 $p=3$。结论为

$$
 \mathcal I \asymp
 \frac{r\, [1+\mathbf{1}_{\gamma=p}\log(1+b)]}{(1+b)^{\min(\gamma,p)}}.
$$

下界来自噪声卷积后的密度变化，临界情形的对数来自多个时间尺度。上界通过联合拟合不同尺度的经验拉普拉斯变换达到。时间戳误差会让相邻差值相关，共享时钟也会产生依赖。第一稿分别用五间隔分块和隐藏时钟相位的条件分布控制整条记录的信息，保留所有零格与时间戳负差值，不按数值重排。共享时钟的阶也适用于已知、未知而固定或独立随机的初相。

### 每个间隔都从零取整

完整记录 $K_i=\lfloor Y_i/\delta\rfloor$ 包括第一格 $K_i=0$。阈值 $K_i<m$ 正好包括 $0,\ldots,m-1$。已知保留率时同共享时钟一栏。未知保留率且 $b$ 有界时仍有 $\mathcal I\asymp r$。未知且 $b$ 足够大时，第一稿第 7 节给出全样本量范围的逆函数公式。

写下端点为 $a_-,\tau_-$，上端点为 $\kappa_+,\tau_+$。令 $\beta_* (t)$ 为 $\kappa(1-\sqrt q)/[\lambda t(1+\sqrt q)]$ 在 $a=a_-,\tau=t$ 的值。未知均值时用 $\kappa=\kappa_+$，已知均值为一时用 $\kappa=\lambda$。定义

$$
 \Psi(d)=\frac{r}{\sqrt{\delta b}}
 \int_{\tau_-}^{\tau_-+d} e^{-b\beta_*(t)}\,dt
 +\mathbf1_{\mu\text{ 预先给定为 }1}\,r^2d .
$$

平方风险与最大的 $d^2$ 同阶，其中 $0\le d\le\tau_+-\tau_-$ 且 $\Psi(d)\le n^{-1/2}$。这里 $d$ 指两个 $\tau$ 的距离。积分保留了指数随参数的变化，不能直接用最坏点的导数代替。第 7 节端点对取固定 $d>0$ 后，检验所需样本量在未知均值时为

$$
 n\asymp r^{-1} b^4 \exp\{2b\beta_*(\tau_-+d)\}.
$$

预先知道真实均值为一时，按校准后的指数计算，再与 $r^{-4}$ 取小者。两者的分界发生在 $b$ 为 $\log(1/r)$ 量级时。若将全部时间和误差宽度统一除以 $r$、真实速率统一乘以 $r$，可换到速率有界的物理模型。此时固定物理刻度对应有界的 $b$。指数样本量结论针对原先均值为常数量级时固定刻度的比较。

### 只保留一个比特的阈值

对已知 $\eta$、两真实均值均为一、$q=1/4$ 与 $q=1/2$，只记 $\mathbf1_{\{Y\le t\}}$。在 $[1/2,3/2]$ 内有唯一完全失效的阈值 $t_\circ=1+3\eta+O(\eta^2)$。当 $\eta=10^{-3}$ 时，核验程序把一个零点夹在 $[1.0030090641924695,1.0030090641924696]$。取 $t=1$ 时，错误率上限 $10\%$ 至少需要 $545\,451\,540\,531$ 个观测。完整的整数分箱还保留了其他阈值，因此不能把这个二元检验套用到全部格数上。

## 多状态可以保证到哪里

第二稿考虑有限不可约连续时间网络，通道计数为 $-1,0,1$，正反通道满足同一亲和力的局部平衡条件，存在净计数非零的闭路。允许带计数的自环。起点按保留事件编号平稳，候选网络可以有不同的状态数、图结构和周期。

给出状态数上界 $M$，取 $L=2M-1$、$J=2M^2+2M+3$。由同一条记录计算连续 $k$ 个间隔之和的拉普拉斯变换 $B_k(s)$。用第二稿第 4.1 节的 $J$ 对显式节点，构成

$$
 C_i = \sum_{k=1}^{L} z_i^{k-1}B_k(s_i).
$$

这 $J$ 个标量的总体值同时确定保留率、亲和力和物理净流。个别隐藏速率与状态数不要求可辨识。论证从总时间指数增长率构造一个实解析反函数，左端点给出保留率，反射中心给出亲和力。再通过生成函数有限化、换基和代数独立性把确定目标所需的标量压缩至 $J$。$J$ 计的是混合统计量个数，每项使用多种连续块长。原作在限定模型中给出的单间隔结论与这里的观测量不同。

### 一致稳定性需要额外约束

- 网络基础速率有上界，每个非平凡割的跨割流量有统一正下界，基础净流、归一化平衡权重和 $\eta/r$ 有正下界，亲和力远离零。实际速率等于基础速率除以 $r$。
- 这些条件允许某些边在极限消失、计数矩阵降秩以及入口链周期改变或带瞬时态。不同状态数逐对比较，未用不可达状态补齐尺寸。
- 用紧集上的多项式方程描述入口矩阵与观测列向量，在 $r=0$ 允许额外解。待控制的目标差先乘 $r$，因而零面上的额外解不破坏零集包含。由有效半代数 Łojasiewicz 不等式给出幂次。
- 用入口链的泊松方程控制单条轨迹上的均方误差。允许已知独立间隔误差或时间戳误差，需节点处的指数二阶矩有界、校正分母有正下界。保留连续独立偏移的分箱也适用。一般网络的确定性共享时钟未纳入此正面结果。

令 $\theta=(e^A,\tau,j)$，其中 $j$ 是基础净流。得到的保守上界为

$$
 \sup\mathbb E\|\widehat\theta-\theta\|^2
 \le C\min(1,r^{-2} n^{-1/D_M}).
$$

$D_M$ 显式但很大，$M=2$ 时已达 $2^{3540}$。常数 $C$ 为存在性常数。这里的价值是证明在紧族上所需样本量有多项式上界，尚不能直接给实验确定样本量。对未经偏移、独立重启的固定分箱，第一稿中的单状态候选已排除同样的一般性多项式保证。

## 复算和证据范围

在当前文件夹运行下列命令。前两条只需 Python 标准库，第三条需 NumPy 和 mpmath。使用 Python 3.12、NumPy 1.26.4 和 mpmath 1.3.0 复算过。

```sh
python -B verify_finite.py
python -B verify_networks.py
python -B cross_resolution.py
```

1. [verify_finite.py](verify_finite.py) 用有理数、指数级数界及几何尾界复核两个具体检验。输出见 [verify_finite.log](verify_finite.log)。
2. [verify_networks.py](verify_networks.py) 用有理数验证周期 $1,2,3,5$ 和存在瞬时入口态的例子，检查矩阵方程、反射、保留后递推及维数计算。输出见 [verify_networks.log](verify_networks.log)。
3. [cross_resolution.py](cross_resolution.py) 重建 [resolution.csv](resolution.csv) 和 [critical.csv](critical.csv)，输出见 [cross_resolution.log](cross_resolution.log)。第一张表用 192 和 384 两档谱积分并加倍截断长度，第二张表用 58 和 80 位精度。共享时钟一列只比较 $0,1,\ge2$ 三类的单步边缘，独立偏移一列只比较极早读数这一事件。多尺度增益是均值差平方除以两方差之和的比值。这些数值诊断没有代替全路径证明。

稿件的有限样本界和渐近定理均待独立数学审读。未处理固定总观测时长、合并同格事件、对单次通道跳跃漏记、依赖保留、未知误差分布或完全未知保留量级。精确可辨识与可实际估计之间仍有距离。

其余补稿的复算命令、依赖与输出分别见 [稳定反演说明](STABILITY.md)、[偏移实验说明](OFFSETS.md) 和 [两状态导读](two-state/README.md)。
