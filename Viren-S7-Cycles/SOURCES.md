# Source and priority record

Cycle Mixing Project · Searches conducted 15–16 December 2026 · [English overview](README.md) · [中文说明](README.zh-CN.md)

## The question actually taken up

Shourya Viren asks **“which other graph families admit UAM?”** in §7, p. 12, in the [first version, 8 December 2026](https://arxiv.org/pdf/2612.12347v1#page=12) and [second version, 10 December 2026](https://arxiv.org/pdf/2612.12347v2#page=12). The [submission history](https://arxiv.org/abs/2612.12347v2) records both dates. We chose the simple cycles as a family and asked how the answer changes under clock restrictions. The question in §7 is open-ended. We do not attribute the cycle specialization, the half-step pattern or a particular asymptotic constant to Viren.

The earlier [Coutinho–Guo survey, Open Problem 4.6](https://www.degruyterbrill.com/document/doi/10.1515/spma-2024-0025/html) asks for spectral graph theory of mixing matrices averaged against arbitrary random variables. [Baptista, Coutinho and Marques](https://doi.org/10.1007/s11128-024-04480-0), first posted as [arXiv 2308.16378](https://arxiv.org/abs/2308.16378) on 31 August 2023 and published in 2024, study such discrete and continuous laws. We adopt their probability-level model and use the evenness of the probabilities to restrict to nonnegative time.

The project is one problem folder with three complementary studies. The first establishes the family result and clock restrictions. The second optimizes the observation horizon and total variation and includes an exactly solved finite example. The third characterizes the asymptotic exact deadline for odd cycles. The general graph classification and the separate parity conjecture for paths are outside the project.

## First pass, before the cycle proof

A comparison with the earlier project folders ruled out repeating their enumeration, graph, probability and other research topics. We considered path mixing in the arXiv preprints of Kang and Viren. The search for existing answers led to public candidate proofs for paths, so we moved to a different graph family. The key prior work examined for the cycle project was as follows.

| Source | What it establishes or contributes here |
|---|---|
| [Godsil, 2013](https://doi.org/10.1016/j.jcta.2013.05.006) and [Adamczak et al., 2007](https://arxiv.org/abs/0708.2096) | The usual long-time average and its obstructions. One cannot choose an arbitrary law in that definition. Repeated cycle eigenvalues give a nonzero mean response. |
| [Ahmadi et al.](https://arxiv.org/abs/quant-ph/0209106), [Godsil, Mullin and Roy](https://doi.org/10.37236/4745), [Cao and Zhu](https://arxiv.org/abs/2607.04207) | Instantaneous or approximate instantaneous mixing. The known results for even and prime cycles pertain to the one-time obstruction in the product corollary. The open deterministic cycle problem is also catalogued as [A36](https://open-quantum-problems.vercel.app/p/A36). |
| [Kang, September 2026](https://arxiv.org/abs/2609.14463) | Random readout on open uniformly coupled spin chains. Includes torus phases, Bohr frequency constraints and the Cartesian-square mechanism. Paths and cycles impose different response equations. |
| [Kang, October 2026](https://arxiv.org/abs/2610.10017) | Uniform average mixing on strongly regular graphs. The nonintegral case includes the pentagon, and the density criterion covers the square. The triangle and square already have deterministic rules. We do not claim these examples as new. |
| [Viren](https://arxiv.org/abs/2612.12347v2) | Finite certificates and path classification up to 63 vertices. The fourth direction in §7 is the family question used here. |
| [Quantum4242, working manuscript](https://github.com/Quantum4242/path-uniform-mixing-classification/blob/main/paper/detailed-proof.md) | A candidate full arithmetic classification for paths, dated 27 November 2026 in the file. We did not try to re-prove it. The detailed comparison during the second pass led to an explicit method credit below. |

## Second pass, after obtaining results

The searches were repeated after the general proof and extended after the work on time bounds and grids. We compared the target equations, the input state, allowed time laws, whether observations repeat during a run, and the quantifiers over sizes and starting sites. This comparison matters when a title uses “uniform mixing” without specifying the model.

### Public manuscripts and code

- **Shared method.** The polynomial $(100-60X+7X^2)^2$ with $X$ the squared magnitude of a phase sum divided by its size occurs in [Quantum4242, Part I, §2](https://github.com/Quantum4242/path-uniform-mixing-classification/blob/main/paper/detailed-proof.md). Paper I §8 credits the expression and its complex-variable version at the point of use. We make no novelty claim for that polynomial. Our normalized pairing, the two real parity groups, the folded-relation estimates and the orbit tests are for cyclic autocorrelation equations. The proof does not assume that the path classification in that manuscript is correct.
- [Marlon Kaulich](https://github.com/marlonka/formal-mathematics/tree/main/path-mixing) treats positive integer readouts on paths under a coprimality condition on the path denominator. [Asakitan's nineteen-site work](https://github.com/Asakitan/p19-random-time-mixing) also uses a discrete clock. The clock restriction itself precedes our work. Our claim concerns every cycle except the square, arbitrary translated algebraic-step grids and minimal support on nonnegative algebraic times.
- [Zeel Patel's public Gist](https://gist.github.com/Kapersky1337/3aba4c2ba1fc4db5b814948f3ef3e1a6), created 12 December 2026, treats a sharp eight-site **path** cutoff. Its subject is relevant to extremal readout laws. The six-cycle and the asymptotic ring problem have distinct equations.
- The [distinct-prime path grids](https://github.com/the-omega-institute/trureturing/blob/dev/Blueprint/D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimeGridMixing.md) and [cyclotomic separation](https://github.com/the-omega-institute/trureturing/blob/dev/Blueprint/D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.md) notes in the *trureturing* repository use related number-field techniques for paths. Our proof conditions the prime-cycle laws on the rational phase, uses permuted regular polygons, and allows a general cycle in the first factor. Both notes were checked on the repository's `dev` branch.
- Further comparisons included [Asakitan's path source list](https://github.com/Asakitan/p24-random-time-mixing/blob/main/SOURCES.md), [Dugongue's path discussion](https://github.com/Dugongue/MathProofs/blob/main/MemoryInvariantTransfers/Science.md) and [a tree average-mixing rank problem](https://github.com/n1stal/conjecture-lab/blob/main/research/2026-12-09-quantum/tree-average-mixing-rank-finiteness/PROOF.md). Search hits mentioning a cycle often concerned a different problem or reproduced earlier articles.

The [file identifiers](references/README.md) record the GitHub content examined, since public branches may change. Repository manuscripts and Gists are useful for prior-art screening and are not treated as peer-reviewed evidence.

### Time bounds and background analysis

- [Konno's weak limit on the line](https://doi.org/10.1103/PhysRevE.72.026113) gives the arcsine background. The time-dependent ring optimization requires uniform estimates, the folded amplitudes and interference.
- [Richter](https://doi.org/10.1088/1367-2630/9/3/072) and [Dhamapurkar and Deng](https://doi.org/10.1016/j.physa.2023.129252) study sampling with repeated measurements. Here the state evolves unitarily until one readout. Extra preparations are only used to define the distribution experimentally.
- The [NIST Airy](https://dlmf.nist.gov/9.7) and [Bessel](https://dlmf.nist.gov/10.20) formulas, the [oscillatory integral estimates of Stein](https://press.princeton.edu/books/hardcover/9780691032160/harmonic-analysis) and standard cyclotomic and transcendence results are background tools. The papers give their specific uses and cite the relevant sections.
- We found no matching public proof of the entire cycle theorem, the exact hexagon horizon, the time-error estimates or the stated finite optimal grid tables in the checked material. This is a search finding, not a guarantee of priority.

### Follow-up on the odd-cycle limit, 16 December 2026

The [first release of this project](https://github.com/wxhbjsdfz-cell/cycle-quantum-mixing/commit/e24bab2697a2d476d41c1e87b87dc1cf9813f4f7) already contains a pair of asymptotic bounds for odd cycles. Paper III reuses the finite angular formulation, the idea of radial interpolation, and the disk inequality of Paper II. The new assertions are convergence, its variational characterization and attainment, stability to the specified exponentially small errors, and bounds excluding 5/4 in continuous time. The numerical half-step pattern was observed in Paper I. Its persistence is not an assumption.

[Bergweiler and Eremenko, 2015](https://www.acadsci.fi/mathematica/Vol40/vol40pp375-383.pdf) characterize limits of zero distributions of polynomials with positive coefficients. Their proof includes sweeping a sector and approximating a measure by atoms. Paper III cites this precedent. The present construction must preserve a prescribed part of the Riesz measure and produce exact zeros for the finite angular readout. We use harmonic replacement on the excess measure, a two-dimensional inverse transform and an exact correction. [Khabibullin, 2025](https://doi.org/10.4213/sm10151e) treats entire functions, zero distributions and subharmonic majorants. The general potential-theoretic background is [Ransford, 1995](https://doi.org/10.1017/CBO9780511623776). The Bessel estimates use [DLMF §§10.6](https://dlmf.nist.gov/10.6), [10.9](https://dlmf.nist.gov/10.9), [10.12](https://dlmf.nist.gov/10.12) and [10.19](https://dlmf.nist.gov/10.19).

After the new estimates, a further search combined `"uniform average mixing" "odd cycles"`, `"2612.12347" "cycles"`, `"quantum walks" "observation horizon"`, `"uniform average mixing" "random" "Bessel"`, the new decimal endpoints and the terms `characteristic functions`, `prescribed zeros`, `positive coefficients` and `subharmonic`. Sources included GitHub file search, web-indexed arXiv records, Gists, Zenodo, individual academic pages, forums and the underlying papers. Hits included older results on infinite averages, article feeds and the eight-site path work above. None of the checked sources supplied an equivalent theorem on the unrestricted odd-cycle limit. A dedicated literature search endpoint returned an access error. We used ordinary indexed searches and direct paper links. Metadata for the potential theory and interval references were also checked with Crossref.

## Search trail and limitations

The search covered arXiv abstracts and papers, publisher pages and DOI metadata, indexed personal and academic sites, GitHub code, repositories and commits, GitHub Gists, indexed Zenodo records, and mathematics and quantum-computing forums. GitHub file searches included the phrases `"uniform average mixing" "cycles"`, `"uniform average mixing" "cycle" "Viren"`, `"uniform average mixing" "integer times"`, `"2612.12347" "cycle"`, `"uniform average mixing" "hexagon"` and `"quantum walks on cycles" "random time"`. Other searches combined the following terms in several ways.

- `continuous-time quantum walks`, `cycles`, `circulants`, `uniform average mixing`, `random observation law`, `readout` and `Bohr frequencies`
- `optimal horizon`, `total variation`, `ballistic`, `Airy`, `Bessel`, `winding`, `parity`, `integer times`, `half-integer` and `C6`
- `site:gist.github.com`, `site:zenodo.org`, `site:mathoverflow.net`, `site:math.stackexchange.com`, `site:quantumcomputing.stackexchange.com`, `site:github.io` and university domains

For example the [Quantum Computing Stack Exchange discussion](https://quantumcomputing.stackexchange.com/questions/28201/continuous-time-quantum-walk-on-a-cycle-transition-matrix) concerns the propagator, which is an input here. General problem-list searches did not supply the specific cycle assertion. The authority for the family question is the paper itself. Some search endpoints, including an arXiv full-text search interface and a problem-list domain, restricted automated access. Direct arXiv records, papers and ordinary indexed searches were used where available. New, private, poorly indexed, non-English or differently phrased material can be missed. No claim of exhaustive absence or independent peer review follows from this record.

**中文要点**　原文第 7 节问及可实现均匀平均混合的其他图族，本项目选取全部环图。路径图的分类、离散时钟及八点路径图的最优截止时间均有前序工作。第一篇第 8 节的复变量多项式已见于 Quantum4242 的路径图文稿，明确列为已有方法。环图上的短关系估计、全长度存在性、代数时刻的最少点数及观测时间误差分析是本项目提交审阅的贡献。第三篇引用了 Bergweiler 和 Eremenko 的正系数多项式零点分布工作。它从前两篇的估计出发，把奇环的精确时间极限化为势论极值问题并给出区间证书。已检索材料中未见同一范围的证明，不能据此认定绝对首创。
