# Formal proof scope

[Main verification record](../VERIFICATION.md) · [Recorded replay](../data/lean-axioms.txt) · [中文研究说明](../README.zh-CN.md)

The development uses Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Both the compiler and the revisions of the dependency checkouts are pinned. Run in this directory with Git, Python 3 and Lean's Elan toolchain manager available.

```sh
lake exe cache get
lake env python3 replay.py
```

Lake uses the checked-in manifest. The first invocation may fetch dependencies. The usual `lake build CycleMixing` is also a way to build the library. For the recorded verification we used a pre-populated Mathlib cache, ran the replay with `lake env` and compiled the local sources into an empty temporary directory, in import order. We did not need a full build of all Mathlib targets. The replay checks the Git revision of each dependency, invokes Lean with warnings treated as errors and inspects every `#print axioms` report. The compiler checks the proof terms. The text audit is an additional safeguard.

## Statements

All names below are in namespace `CycleMixing` unless otherwise qualified.

| Module | Checked content |
|---|---|
| [Fourier](CycleMixing/Fourier.lean) | Character orthogonality, the unnormalized cyclic Fourier sum, expansion of its squared modulus, and the finite weighted inversion criterion |
| [Moments](CycleMixing/Moments.lean) | The nonnegative weighted square yielding the cubic inequality, the norm cap, the last contradiction from given moment and test estimates, and the implication of a balanced certificate |
| [Response](CycleMixing/Response.lean) | Reality of the response, the finite-law criterion, and explicit mode reductions on four and six vertices |
| [Hexagon](CycleMixing/Hexagon.lean) | Existence and uniqueness of the specified cubic root in its isolating interval, signs of weights, attainment, the nonnegative dual polynomial, and the finite-law extremum |
| [Laws](CycleMixing/Laws.lean) | Borel integration of the response, the four- and six-vertex tests, and conversion from finite weights to atomic measures |
| [HexagonLaw](CycleMixing/HexagonLaw.lean) | Earliest endpoint and uniqueness of the optimizing probability measure, allowing arbitrary Borel laws |
| [TwoTimes](CycleMixing/TwoTimes.lean) | The complete ordered two-cosine test, attainment, exclusion of one atom, the lower bound on the two-time endpoint and its strict delay |
| [Evolution](CycleMixing/Evolution.lean) | Diagonalization of the adjacency matrix exponential, unitarity and conservation, and the link from the actual matrix probabilities to the preceding results |
| [Odd](CycleMixing/Odd.lean) | Exact reduction to the prescribed positive sine nodes for every odd cycle, and three conditional implications used in Paper III |
| [Root](CycleMixing.lean) | Import of the whole chain and repeated axiom reports for key results |

In [Evolution](CycleMixing/Evolution.lean), `UAM n μ` quantifies over **both** starting and ending vertices and integrates the squared norm of the matrix entry. The assumption $3\le n$ in `matrix_test` ensures the two neighbors are distinct. The mode response in Lean is the unnormalized sum $\beta_r=n S_r$. Its vanishing agrees with all three papers. Times are real and nonnegative support is imposed by the endpoint hypotheses where needed. Probability measures are countably additive Borel measures on the real line. For the criterion over all real times one may reflect negative times without changing probabilities, since the adjacency matrix is real.

- `square_law` is the exact equivalence with $\cos(2t)=0$ almost everywhere.
- `hexagon_horizon` includes existence, optimality against all Borel probability measures with a bounded nonnegative time, and uniqueness as a measure on the optimal interval. It produces the root and its law in the conclusion.
- `hexagon_pair` sorts the two times by their cosines. Either ordering is accessible by swapping the two atoms and their masses. The endpoint comparison uses `Hexagon.two_horizon` and `Hexagon.two_is_later`.
- `odd_response` uses the inverse of two modulo $n$. For odd $n\ge 3$, `odd_readout` reduces the original matrix definition to the zeros of the averaged cosine sum at $\sin(\pi j/n)$ for $1\le j\le(n-1)/2$. It assumes only a Borel probability law on the real line.
- `positive_combination` verifies the dual argument for a finite inequality system given nonnegative multipliers, normalization and exact cancellation. The arithmetic implications `secant_margin` and `correction_margin` take the relevant slope and value inequalities as hypotheses. Lean does not verify the disk integrals, the linear solve or those analytic inputs.
- `no_separator` and `orbit_certificate` are conditional implications with their numerical inequalities or matrix equalities **explicitly in the hypotheses**. They do not prove those inputs for every cycle.

## Boundaries

The 1.1 replay compiled ten source files and returned 52 axiom reports for 42 distinct declarations. The earlier nine-file count in the first release records its original scope. All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. The local sources introduce no axioms or proof placeholders. No finite search, interval arithmetic program or Python assertion is imported as an axiom.

The full cyclotomic counting argument, passage from characters to exact clocks, the transcendence argument, the infinite families of product graphs and the asymptotic analysis are outside this formalization. For their proofs and the role of the finite checks, use the papers and the [verification record](../VERIFICATION.md).

**中文摘要**　这里形式化了真实邻接矩阵指数与谱和的等价、幺正性和守恒、Borel 分布的 Fourier 判据、四环的充要条件、六环最早分布的存在性及唯一性，以及两时刻分类与最早截止时间的比较。新增奇环零点判据直接从矩阵条件推出，反向推导也已验证。矩估计、轨道证书、正线性组合及两处标量推理均以明确假设为前提。全体环图的存在性定理、代数时钟的最少点数、笛卡尔积和渐近分析尚未端到端形式化。复现输出只依赖 Lean 的三项标准基础公理。
