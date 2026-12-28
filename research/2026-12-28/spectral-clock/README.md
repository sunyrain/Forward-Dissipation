# 有限状态计数器的谱反射与高斯时钟自校准

Jiangjie Qiu，2026 年 12 月 28 日。独立英文研究补稿，数学审阅待完成。OpenAI Codex 参与推导、代码、核算和排版。见 [Clock-Reflection.pdf](Clock-Reflection.pdf) 与 [Clock-Reflection.tex](Clock-Reflection.tex)。

## 结论与条件

网络有不超过 $M$ 个状态，单亲和力、统一正漂移、统一有向割下界和有界速率。基准速率除以 $r$，每次首次到达整数新高位后，以 $r\tau$ 的概率独立保留。$r$ 已知，$\tau$ 未知。每个保留间隔单独测量为

$$Z=Y+\sigma(b+\sqrt{2w}\xi),\qquad r\le\sigma\le1.$$

$\sigma$ 是已知尺度，$b,w$ 均可未知有界且允许 $w=0$。标准高斯误差独立，不丢弃负值。无需参考样本。记 $\beta=r/\sigma$。

* **一般网络的多项式节点方案**。取 $D=4M^2(4M+1)$，选择任意 $D+2$ 个不同正频率，在每个频率上测连续 $1$ 到 $2M-1$ 个间隔同频变换。对 $(v,\tau,j,b,w)$ 给出一致平方风险上界
  $$C\min\{1,\beta^{-2(D-1)}/(n\sigma^{2M-1})\}.$$
  同频块的谱提取取自前稿。这一结果新增的是两项未知时钟误差的统一分离和粗精度的显式代价。
* **短窗口方案**。单独恢复时钟最多需要 $\max(1,2\lfloor M/2\rfloor)$ 个连续间隔。若所有中心都有 $\alpha U\mathbf1>0$，一个间隔就足够。与已有精确时长逆估计结合，所需长度取原有长度与校准长度的较大者。二状态全类由两个间隔即可，前向率秩下降、计数周期变化及一步正向通过率降为零都允许。$\sigma$ 与 $r$ 同阶时，其平方风险上界是 $C\min(1,1/(nr^2))$。
* **两种方案的区别**。一般网络的多项式节点方案对粗精度有较小的已证损失。短窗口方案的已证节点数和粗精度损失很大，优势在于 $\sigma$ 与 $r$ 同阶时缩短所需的连续记录长度。正文 §10.1 有二元频率网格变体。§11.1 可将有理频率的统计量压缩为 $2M^2+2M+7$ 个线性输出，内部仍需要原始变换。

## 证明骨架

设 $F(u)=\psi(-\log(1+\tau u))$，其中 $\psi$ 是倾斜生成元的主特征值。反射 $R(u)=(1/[v(1+\tau u)]-1)/\tau$ 满足 $F(R(u))=F(u)$。若归一化差趋零，误差多项式 $P(s)$ 的极限与谱反射满足

$$\dot R(u)=\big[(r+u)R'(u)-r-R(u)\big]P(F(u)).$$

当 $u\to\infty$，左侧有界，方括号趋于严格正的 $1/\tau-r$。因 $F(u)\to\infty$，多项式的一次和二次系数只能同时为零。正文 §§5–7 用正规族、隐式导数计数和积分 Vandermonde 矩阵证明稳定性与有限节点代价。

若 $\alpha U\mathbf1=0$，任何相位都不能只含一个状态，否则该相位上存在直接通过的正稳态贡献。故计数周期不超过 $M/2$。§§8–10 利用先前相位商空间结果，仅延拓第一个频率，随后在物理分支上读主特征值，避开无穷远的一步通过率退化。

## 范围和依赖

本稿提供充分界，不声称一般网络下的最优幂次。单状态高斯误差的最优阶另见 *The cost of calibrating a coarse clock for sparse forward passages*。本文不涵盖共享时间戳差分、量化或多亲和力。若另有未知公共增益，速率会与时间单位混淆。

同频谱提取与部分代数维数论证依赖 *Lipschitz recovery from finitely many forward-passage transforms*。短窗口转移还依赖 *Short blocks for a finite hidden counter* §§3–4、7 的相位回返和稳定解析图表。各短长度结论分别调用正文第 5 页所列既有精确时长逆定理，相关工作稿仍待独立审读。

## 复核入口

运行下列命令，Python 需安装 SymPy。见 [verify_reflection.py](verify_reflection.py) 和 [verification.txt](verification.txt)。

~~~text
python -I -B verify_reflection.py
pdflatex -interaction=nonstopmode -halt-on-error Clock-Reflection.tex
pdflatex -interaction=nonstopmode -halt-on-error Clock-Reflection.tex
~~~

精确核算包括三组反射切向秩、五组谱行列式次数、27 个正积分矩阵行列式、四组生成函数比较，并对周期 1 到 8 的无直接通过物理实例验证 72 个相位商矩。有限核算不能替代一般的正规族、延拓和一致性证明。
