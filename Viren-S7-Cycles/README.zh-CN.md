# 环图量子行走的单次随机观测

[English](README.md) · [来源与查重](SOURCES.md) · [核验记录](VERIFICATION.md) · [Lean](formal/README.md) · [引用信息](CITATION.cff)

**Cycle Mixing Project** · 由 OpenAI Codex 生成 · 2026 年 12 月 16 日 · **未经同行评审**

## 问题与结论

[Shourya Viren 第 7 节第 12 页](https://arxiv.org/pdf/2612.12347v2#page=12) 提出，还有哪些图族能实现均匀平均混合？论文[第一版](https://arxiv.org/abs/2612.12347v1) 于 2026 年 12 月 8 日发布。我们选取**全部简单环图**回答这一问题，并进一步研究带截止时间的优化。这两项具体问题由本项目提出。Viren 另提的奇偶猜想针对路径图。此前 [Coutinho 和 Guo 的问题 4.6](https://doi.org/10.1515/spma-2024-0025) 已提出要为一般随机观测分布发展谱理论。

设 $C_n$ 的邻接矩阵为 $A$，$n\ge3$。从顶点 $a$ 出发，按分布 $\mu$ 随机抽取一个非负时间 $t$，只测量一次位置。目标为

$$
\int \left|\left(\exp(\mathrm{i}tA)\right)_{ba}\right|^2\,d\mu(t)=1/n
\qquad \text{for all }a,b .
$$

我们给出计算机辅助证明，**每个 $C_n$ 都存在这样的分布**，且所有起点共用同一分布。等式描述多次独立制备、每次只读出一次所得到的概率。各个抽中时刻本身可以不均匀。无限时间平均、单个确定时刻和自由选择观测时间分布是三个不同的问题。

## 四篇配套预印本

内容 | English | 中文
---|---|---
环图的精确均匀平均混合 | [PDF](paper/paper.pdf) · [TeX](paper/paper.tex) | [PDF](paper/paper-zh.pdf) · [TeX](paper/paper-zh.tex)
量子行走的观测时间界 | [PDF](paper/time.pdf) · [TeX](paper/time.tex) | [PDF](paper/time-zh.pdf) · [TeX](paper/time-zh.tex)
奇环精确混合时间的变分极限 | [PDF](paper/limit.pdf) · [TeX](paper/limit.tex) | [PDF](paper/limit-zh.pdf) · [TeX](paper/limit-zh.tex)
偶环精确混合时间的幂次下界 | [PDF](paper/even.pdf) · [TeX](paper/even.tex) | [PDF](paper/even-zh.pdf) · [TeX](paper/even-zh.tex)

### 1. 精确混合与时钟

- $C_4$ 的充要条件是 $\cos(2t)=0$ 几乎处处成立。其他环图在任意延迟后都可使用光滑紧支撑密度，也可在任意非负起点、正代数数步长的等差时钟的任意尾段中取有限多个时刻。
- 当 $n\ne4$ 且只允许非负代数数时刻时，最少恰需 $\lfloor n/2\rfloor+1$ 个不同时刻。每个最小方案的权重在代数数域上线性无关。允许任意实数时刻后，这一下界不再适用。
- 结论还推广到一个环与若干长度互异、至少为五且均不整除原环长度的素数环的笛卡尔积。对边长只能是素数或四的积图，混合失败的充要条件是至少为五的某个素数重复出现，或一个四与至少两个三同时出现。
- [整数时钟的最早截止时间](data/horizons.csv)覆盖 $3\le n\le256$ 中除四环以外的所有长度。四环在整数时钟上不可行。在 $t=j/2$ 的半步网格上，所有 $3\le n\le255$ 的奇数及至 2049 的[额外 26 个环长](data/half-extra.txt)，最早可行的最后下标都是 $\lfloor(5n+4)/8\rfloor$。实际截止时间是该下标的一半。推广到全部奇数仍为开放问题。

![Certified integer horizons](figures/integer.png)

### 2. 最迟需要等到什么时候？

第二篇用 $A$ 表示时间比例，用 $A_n$ 表示邻接矩阵。要求 $0\le t\le An/4$，最小化平均位置分布到均匀分布的总变差距离，记最优值为 $\mathcal E_n(A)$，零误差的最早截止时间为 $T_n$。当跃迁能量为 $J\ne0$ 时，无量纲时间为 $|J|t_{\rm lab}/\hbar$。每单位无量纲时间的最大群速度为两个格点。

- 固定 $A\ge0$，最优误差趋于 $\max(1-A,0)$。固定 $0<A<1$，相对于 $1-A$ 的首项改善量渐近等于 $A^{1/3}(\log n/n)^{2/3}/2$。
- 在整个 $|A-1|=O(n^{-2/3})$ 窗口内，最优误差为 $n^{-2/3}$ 阶。在临界尺度上，任何渐近均匀的方案中，$r=4t/n$ 的极限分布都相同，其在 $(0,1)$ 上的密度为 $r/\sqrt{1-r^2}$。
- 固定 $A>1$，奇环可达指数小的误差。第二篇沿奇数环长得到的初步界为 $1.24965\le\liminf 4T_n/n\le\limsup 4T_n/n\le1.343$。
- 沿偶数环长，固定 $A>1$ 时最优误差为 $1/n$ 阶。当 $A=1+\delta$ 且 $0\le\delta\le1/4$ 时，最优误差一致地与 $1/(n\sqrt{\delta+n^{-2/3}})$ 同阶。第二篇给出初步下界 $T_n=\Omega(n\sqrt{\log n})$。
- 对六环，唯一最早方案使用三个时刻，截止于 $2.6957875757\ldots$。存在两时刻方案，但最早截止于稍后的 $2.6973626544\ldots$。代数公式与最优性证明见第二篇第 9 节。

![Errors of explicit observation protocols](figures/protocols.png)

第二张图展示具体方案的实际误差，右图以各方案的理论首项作归一化。这里的浮点计算没有求取最优值。

### 3. 奇环的精确混合时间有极限

把误差允许到 $\epsilon$ 时的最早截止时间记为 $T_n(\epsilon)$，于是 $T_n(0)=T_n$。第三篇证明，对任意 $0\le\epsilon_n\le\exp(-5n/8)$ 都有

$$
1.249792 < \gamma
= \lim_{\substack{n\to\infty\\ n\ \mathrm{odd}}}\frac{4T_n(\epsilon_n)}{n}
= \lim_{\substack{n\to\infty\\ n\ \mathrm{odd}}}\frac{4T_n}{n}
\le 1.249799 < \frac54.
$$

这个极限等于一个平面势论问题中可以取到的最小值。环图 Fourier 响应的指定零点在极限中给出反正弦分布，时间分布的非负性使每条水平线上的最大值都能在虚轴取得。反向构造先得到非负径向密度，再校正有限角度带来的误差。圆盘平均不等式和显式周期势分别给出下界与上界。它们改进了第二篇中的奇环估计。[原版本中的两篇论文](https://github.com/wxhbjsdfz-cell/cycle-quantum-mixing/tree/e24bab2697a2d476d41c1e87b87dc1cf9813f4f7/Viren-S7-Cycles/paper)保持原样。

因此半步样例所提示的 $5/4$ 可从连续时间极限中排除。半步网格自身的极限仍然未知。现有证明也没有给出收敛开始显现的具体环长、$\gamma$ 的闭式或偶环的匹配上界。

### 4. 偶环精确混合时间的幂次下界

存在绝对常数 $c,C>0$，使所有充分大的偶数 $n$ 满足

$$
\mathcal E_n(A)\ge \frac{1}{n}\exp(-C A^2)
\quad (1\le A\le c n^{1/7}),\qquad T_n\ge(c/4)n^{8/7}.
$$

第一个不等式适用于给定时间区间内的任意观测分布。取最大的允许值 $A$ 就得到第二个不等式。偶环的 Fourier 响应包含两组交错的角度网格。对它们插值，可以约束绕环传播时的相位。另一方面，给起点对面各个位置的概率赋予特定权重，可以检出这些相位无法抵消的贡献。第四篇给出解析证明，并在末节举例说明相位约束为何不可省略。最优指数以及匹配上界仍然未知。

## 证据与原创性

证明把环图的 Fourier 响应、有限范围的整数证书和其余范围的一致矩不等式结合起来。第一篇第 8 节使用的复变量多项式在 [Quantum4242 的路径图文稿](https://github.com/Quantum4242/path-uniform-mixing-classification/blob/main/paper/detailed-proof.md) 中已有，正文明确致谢。针对环图的部分包括实变量奇偶分解、折叠后短关系的计数，以及对所有长度排除分离泛函的论证。观测时间界属于另一项优化。[查重记录](SOURCES.md)所列范围内尚未找到同等结论的在先公开证明，优先权仍有不确定性。

Lean 形式化验证了从矩阵指数到 Fourier 判据的推导、守恒、四环和六环结果、奇环的正弦零点判据、双网格判据、总变差不等式以及若干推理环节。全体环图主定理和渐近分析尚未全部形式化。数值示例独立于证明。

## 复现

在本目录使用 Python 3.13、C++17 编译器和独立环境。安装依赖后，可用 `quick` 抽查前两篇，用 `limit` 核验第三篇，用 `even` 对第四篇进行数值检查。`full` 包含四篇的核验、两套完整的轨道重算及所有网格证明。

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 verify.py quick
python3 verify.py limit
python3 verify.py even
python3 verify.py full
```

最大网格实例需数 GB 内存。仅核验存在性证明时，`python3 verify.py existence` 不需要第三方 Python 库。四篇论文共八份 PDF 均可用 Tectonic 0.17.0 和随附图片执行 `bash paper/build.sh` 重编译。核验范围与输出详见[核验记录](VERIFICATION.md)和 [Lean 复现说明](formal/README.md)。
