# 随机观测时刻下的环图量子行走

[English](README.md) · [研究说明](Viren-S7-Cycles/README.zh-CN.md) · [核验记录](Viren-S7-Cycles/VERIFICATION.md) · [来源与查重](Viren-S7-Cycles/SOURCES.md)

**Cycle Mixing Project** · 由 OpenAI Codex 生成 · 2026 年 12 月 16 日 · **未经同行评审的研究预印本**

从圆环上任意一个顶点放出一个量子行走者。只测量一次，如果可以预先随机抽取测量时刻，能否让每个位置都恰好等可能，且各个起点共用同一种时刻分布？

第一篇论文给出计算机辅助证明，结论对**每个简单环图**都成立。第二篇研究给观测设置最后期限后的误差。当跃迁能量绝对值和 $\hbar$ 均取一时，关键时间尺度是 $n/4$。超过这一时间尺度后，奇环和偶环可达到的精度出现显著差异。

用 $T_n$ 表示能实现精确均匀的最早截止时间。第三篇证明，沿奇数环长，$4 T_n/n$ 收敛到常数 $\gamma$，且 **$1.249792<\gamma\le 1.249799$**。即使允许 $\exp(-5n/8)$ 的总变差误差，极限仍相同。第四篇证明，沿偶数环长有 **$T_n=\Omega(n^{8/7})$**，所以无论常数取多大，按环长的固定倍数设置截止时间，最终都无法精确混合。两项结果分别改进了第二篇中的奇环与偶环时间界。

第五篇确定了 [3 到 257 的全部 128 个奇环](Viren-S7-Cycles/data/deadlines.csv) 各自的最早观测分布，并证明每个都唯一。例如在七环上，以约 $42.01\%$ 的概率选时刻 $0.90006$，其余选 $1.90458$，采用证书给出的精确参数就能得到均匀分布。即使允许无限多个候选时刻，也无法把最后时刻提前。对任意奇素数阶 $n$，第五篇还给出了精确均匀且能通过调整参数覆盖附近所有反射对称分布的最少点数 $\lceil(n+1)/4\rceil$。

第六篇问，如果只能在时钟走到整格时读出，最早能在哪一格完成？七环上取步长 $1/21$，把连续截止时间向上取整得到第 40 格，实际却**需要等到第 41 格**。[Lean 证明](Viren-S7-Cycles/formal/CycleMixing/Seven.lean)同时覆盖上下界。文中给出充分细的网格上的精确取整规则和多等一格的计数律，并证明沿奇环增长，只要时钟覆盖半径趋于零，极限常数就与连续观测相同。

**离线交互导读**　[下载仓库 ZIP](https://github.com/wxhbjsdfz-cell/cycle-quantum-mixing/archive/refs/heads/main.zip) 并解压，在本地打开 [Viren-S7-Cycles/reader.html](Viren-S7-Cycles/reader.html)。可以切换环长和观测权重，查看七环为何要多等一格，也可以直接打开中英文论文。页面上的浮点演示只用来帮助理解。

| 论文 | 中文 | English |
|---|---|---|
| 精确混合、代数时刻最少点数、笛卡尔积与网格证书 | [PDF](Viren-S7-Cycles/paper/paper-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/paper-zh.tex) | [PDF](Viren-S7-Cycles/paper/paper.pdf) · [LaTeX](Viren-S7-Cycles/paper/paper.tex) |
| 观测时间界、最优误差与六环极值分布 | [PDF](Viren-S7-Cycles/paper/time-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/time-zh.tex) | [PDF](Viren-S7-Cycles/paper/time.pdf) · [LaTeX](Viren-S7-Cycles/paper/time.tex) |
| 奇环精确混合时间的变分极限 | [PDF](Viren-S7-Cycles/paper/limit-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/limit-zh.tex) | [PDF](Viren-S7-Cycles/paper/limit.pdf) · [LaTeX](Viren-S7-Cycles/paper/limit.tex) |
| 偶环精确混合时间的幂次下界 | [PDF](Viren-S7-Cycles/paper/even-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/even-zh.tex) | [PDF](Viren-S7-Cycles/paper/even.pdf) · [LaTeX](Viren-S7-Cycles/paper/even.tex) |
| 稀疏随机观测、例外时钟与奇环最早分布 | [PDF](Viren-S7-Cycles/paper/sparse-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/sparse-zh.tex) | [PDF](Viren-S7-Cycles/paper/sparse.pdf) · [LaTeX](Viren-S7-Cycles/paper/sparse.tex) |
| 奇环上的离散时钟、取整与渐近时间 | [PDF](Viren-S7-Cycles/paper/mesh-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/mesh-zh.tex) | [PDF](Viren-S7-Cycles/paper/mesh.pdf) · [LaTeX](Viren-S7-Cycles/paper/mesh.tex) |

这项工作回答 [Viren 第 7 节](https://arxiv.org/pdf/2612.12347v2#page=12) 所问其他图族中的环图情形，也涉及 [Coutinho 和 Guo 的问题 4.6](https://doi.org/10.1515/spma-2024-0025)。所有图的一般分类和在单个确定时刻达到均匀的环图问题仍然开放。形式化范围见 [Lean 说明](Viren-S7-Cycles/formal/README.md)。

## 复现主定理的计算部分

在仓库根目录执行以下命令。需要 Python 3.10 或更高版本及 C++17 编译器。

```sh
cd Viren-S7-Cycles
python3 verify.py existence
```

[问题目录](Viren-S7-Cycles/) 还包含第二套独立核验程序、区间算术程序、全部证书、绘图数据和源文件。有限计算只承担证明的一部分，其余环长由第一篇论文中的一致估计覆盖。
