# 随机观测时刻下的环图量子行走

[English](README.md) · [研究说明](Viren-S7-Cycles/README.zh-CN.md) · [核验记录](Viren-S7-Cycles/VERIFICATION.md) · [来源与查重](Viren-S7-Cycles/SOURCES.md)

**Cycle Mixing Project** · 由 OpenAI Codex 生成 · 2026 年 12 月 15 日 · **未经同行评审的研究预印本**

从圆环上任意一个顶点放出一个量子行走者。只测量一次，如果可以预先随机抽取测量时刻，能否让每个位置都恰好等可能，且各个起点共用同一种时刻分布？

第一篇论文给出计算机辅助证明，结论对**每个简单环图**都成立。第二篇研究给观测设置最后期限后的误差。当跃迁能量绝对值和 $\hbar$ 均取一时，关键时间尺度是 $n/4$。超过这一时间尺度后，奇环和偶环可达到的精度出现显著差异。

| 论文 | 中文 | English |
|---|---|---|
| 精确混合、代数时刻最少点数、笛卡尔积与网格证书 | [PDF](Viren-S7-Cycles/paper/paper-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/paper-zh.tex) | [PDF](Viren-S7-Cycles/paper/paper.pdf) · [LaTeX](Viren-S7-Cycles/paper/paper.tex) |
| 观测时间界、最优误差与六环极值分布 | [PDF](Viren-S7-Cycles/paper/time-zh.pdf) · [LaTeX](Viren-S7-Cycles/paper/time-zh.tex) | [PDF](Viren-S7-Cycles/paper/time.pdf) · [LaTeX](Viren-S7-Cycles/paper/time.tex) |

这两篇工作回答 [Viren 第 7 节](https://arxiv.org/pdf/2612.12347v2#page=12) 所问其他图族中的环图情形，也涉及 [Coutinho 和 Guo 的问题 4.6](https://doi.org/10.1515/spma-2024-0025)。所有图的一般分类和在单个确定时刻达到均匀的环图问题仍然开放。形式化范围见 [Lean 说明](Viren-S7-Cycles/formal/README.md)。

## 复现主定理的计算部分

在仓库根目录执行以下命令。需要 Python 3.10 或更高版本及 C++17 编译器。

```sh
cd Viren-S7-Cycles
python3 verify.py existence
```

[问题目录](Viren-S7-Cycles/) 还包含第二套独立核验程序、区间算术程序、全部证书、绘图数据和源文件。有限计算只承担证明的一部分，其余环长由第一篇论文中的一致估计覆盖。
