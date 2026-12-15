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
| [Even](CycleMixing/Even.lean) | Real angular grids for both parities, bounds in total variation, the kernel at a single frequency, the phase inequality and the diagonal identity |
| [Chirp](CycleMixing/Chirp.lean) | Quadratic phases, the directional derivative of their autocorrelation, the cosine basis and the prime case |
| [Rigidity](CycleMixing/Rigidity.lean) | Squarefree criterion on the actual odd cyclic group, Fourier inversion and an explicit perturbation for the converse |
| [Contact](CycleMixing/Contact.lean) | Conditional Borel-law uniqueness and minimum endpoint deduced from the matrix condition and a supporting test |
| [SmallOdd](CycleMixing/SmallOdd.lean) | Exact earliest times and unique laws on three and five vertices from the matrix exponential |
| [SevenInt](CycleMixing/SevenInt.lean) | Integer recurrences, two positive simplices and sign bounds on the full lists of seven-cycle test points |
| [SevenAngles](CycleMixing/SevenAngles.lean) | Algebraic bounds on the actual eigenvalues and six one-step cosines |
| [SevenBounds](CycleMixing/SevenBounds.lean) | Error propagation through 82 half-ticks and the three response formulas |
| [SevenUpper](CycleMixing/SevenUpper.lean) | Signed determinants, positive weights and exact probability measures from the spectral bounds |
| [Seven](CycleMixing/Seven.lean) | A continuous interval exclusion, a discrete prefix exclusion and the complete counterexample to direct rounding |
| [Root](CycleMixing.lean) | Import of the whole chain and repeated axiom reports for key results |

In [Evolution](CycleMixing/Evolution.lean), `UAM n μ` quantifies over **both** starting and ending vertices and integrates the squared norm of the matrix entry. The assumption $3\le n$ in `matrix_test` ensures the two neighbors are distinct. The mode response in Lean is the unnormalized sum $\beta_r=n S_r$. Its vanishing agrees with all six papers. Times are real and nonnegative support is imposed by the endpoint hypotheses where needed. Probability measures are countably additive Borel measures on the real line. For the criterion over all real times one may reflect negative times without changing probabilities, since the adjacency matrix is real.

- `square_law` is the exact equivalence with $\cos(2t)=0$ almost everywhere.
- `hexagon_horizon` includes existence, optimality against all Borel probability measures with a bounded nonnegative time, and uniqueness as a measure on the optimal interval. It produces the root and its law in the conclusion.
- `hexagon_pair` sorts the two times by their cosines. Either ordering is accessible by swapping the two atoms and their masses. The endpoint comparison uses `Hexagon.two_horizon` and `Hexagon.two_is_later`.
- `odd_response` uses the inverse of two modulo $n$. For odd $n\ge 3$, `odd_readout` reduces the original matrix definition to the zeros of the averaged cosine sum at $\sin(\pi j/n)$ for $1\le j\le(n-1)/2$. It assumes only a Borel probability law on the real line.
- `parity_criterion` uses the two angular grids of Paper IV with offset determined by the frequency modulo two. `grid_coefficient` identifies the coefficient with the Fourier transform of the deviation of the averaged matrix probabilities from the uniform law. For these actual deviations, `grid_small` bounds each nonzero coefficient by twice total variation, and `site_small` bounds each coordinate by total variation. These conclusions hold for all lengths at least three. Paper IV uses evenness in the subsequent analysis.
- `displacement_kernel` verifies the Fourier identity for an individual nonnegative integer frequency. Pairing with its conjugate covers negative frequencies. `phase_inequality` checks the trigonometric inequality in §6.1, and `diagonal_split` checks the rearrangement in equation (6.3).
- `positive_combination` verifies the dual argument for a finite inequality system given nonnegative multipliers, normalization and exact cancellation. The arithmetic implications `secant_margin` and `correction_margin` take the relevant slope and value inequalities as hypotheses. Lean does not verify the disk integrals, the linear solve or those analytic inputs.
- `no_separator` and `orbit_certificate` are conditional implications with their numerical inequalities or matrix equalities **explicitly in the hypotheses**. They do not prove those inputs for every cycle.

- `chirp_derivative` is a derivative at zero of a one-parameter angular tilt on the finite group. For odd $n$ and a unit $a$ modulo $n$, `chirp_rigidity_iff` tests the unnormalized correlation at every residue with $1\le r\le \lfloor n/2\rfloor$. The only even real angle perturbation vanishing at index zero with zero derivative in every tested row is zero **if and only if** $n$ is squarefree. For the converse the proof constructs a cosine perturbation minus its constant at zero. This concerns the local phase calculation, before the inverse function and density arguments.
- `certified_horizon` starts from `UAM` for the proposed law and each competitor. It assumes an endpoint atom of positive mass, a nonnegative linear combination of nonzero responses, containment of its zero set in a set of contacts, and affine interpolation on that set. The latter means that constants and the selected responses span every function on the contact set. Given those hypotheses it proves the earliest bound and equality of laws on the optimal window. The individual interval certificates and interpolation matrices are verified outside Lean.

- `Triangle.first` and `Pentagon.first` prove `UniqueFirst` at $2\pi/9$ and $2\pi/5$ respectively. This includes attainment, finite endpoint, a positive terminal atom, the lower bound against every competing Borel probability law and uniqueness whenever the competing window ends no later. On three vertices the optimal law is a point mass. On five it charges zero and the endpoint, with the latter mass $5/(5-\beta_1(2\pi/5))$. Both proofs establish all required signs and contact hypotheses analytically in Lean.

- `Seven.rounding` bundles four claims. An exact law exists on $[0,40/21]$ and none exists on $[0,39/21]$. On times $j/21$ with $j$ a nonnegative integer a law exists through index 41, and every successful finite prefix ends at index 41 or later. The proof uses the original matrix condition and arbitrary Borel competitors. Integer sign checks use `decide +kernel`. The algebraic and trigonometric enclosures and the positivity of the true determinants are proved in Lean. No externally computed approximation to $T_7$ is assumed. The result does not specify the continuous optimum more precisely or prove its uniqueness.

## Boundaries

The 1.4 replay compiled 20 source files and returned 102 axiom reports for 84 distinct declarations. Earlier releases recorded nine files in 1.0, ten in 1.1, eleven in 1.2 and fifteen in 1.3. All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. The local sources introduce no axioms or proof placeholders. No finite search, interval arithmetic program or Python assertion is imported as an axiom.

The full cyclotomic counting argument, passage from characters to exact clocks, the transcendence argument, the infinite families of product graphs, the assembly of phase branches, the solution count, the sensitivity formulas, general mesh and counting theorems and the asymptotic analysis are outside this formalization. For their proofs and the role of the finite checks, use the papers and the [verification record](../VERIFICATION.md).

**中文摘要**　这里形式化了真实邻接矩阵指数与谱和的等价、幺正性和守恒、Borel 分布的 Fourier 判据、四环的充要条件、六环最早分布的存在性及唯一性，以及两时刻分类与最早截止时间的比较。奇环零点判据和双角度网格判据均直接与矩阵条件等价。第四篇的总变差不等式、单频率核、相位不等式和对角恒等式也已验证。第五篇还形式化了二次相位导数及其在偶角度向量上核平凡的无平方因子充要条件，证明了给定非负检验、零点集、接触点插值和终点质量等条件时最早分布的唯一性。三环和五环的最早分布与唯一性已从矩阵条件直接证明，无需数值前提。第六篇七环反例的连续上下界与网格上下界全部从矩阵条件证明，整数检验在内核中执行。七环连续最早时间的高精度包围、一般奇环的接触点与取整系数仍由区间算术检验。矩估计、轨道证书、正线性组合及两处标量推理均以明确假设为前提。全体环图的存在性定理、代数时钟的最少点数、笛卡尔积和渐近分析尚未端到端形式化。复现输出只依赖 Lean 的三项标准基础公理。
