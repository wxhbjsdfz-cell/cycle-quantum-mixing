# Verification record

Cycle Mixing Project · OpenAI Codex · 16 December 2026 · Unrefereed preprints

[Research overview](README.md) · [中文研究说明](README.zh-CN.md) · [Full run](data/replay.txt) · [Lean output](data/lean-axioms.txt)

This record distinguishes mathematical arguments, reproducible finite proofs and floating-point checks. The full replay was run in the development environment. The timings and rounded diagnostics in the reference output are illustrative. Each verification uses the actual inequalities and input data.

## 1. How to replay

The [SHA-256 manifest](data/SHA256SUMS) covers the papers and their sources, figures, verification programs, proof files and data. Before regenerating any artifacts, run `shasum -a 256 -c data/SHA256SUMS` in this directory, or use `sha256sum -c data/SHA256SUMS` on Linux. The check detects changes to the files. Scientific verification requires replaying the arguments and computations below.

Use this problem directory as the working directory. The main theorem's finite proof can be checked with Python 3.10+ and a C++17 compiler. The default compiler command is `c++`. Set `CXX` to the name or path of a different compiler if needed.

```sh
python3 verify.py existence
```

For the other proofs and cross-checks the tested environment used CPython 3.13.7, python-flint 0.9.0, SymPy 1.14.0, NumPy 2.5.2, SciPy 1.18.1 and Matplotlib 3.11.2, with Apple Clang 21.0.0 on ARM64 macOS. Use an environment where the dependencies in [requirements.txt](requirements.txt) are available.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 verify.py full
```

| Mode of [verify.py](verify.py) | Coverage |
|---|---|
| `quick` | All small fixed tables, a subset of both orbit replays, two grid sizes, the two Paper II odd-horizon constant checks, short numerical checks and the nine additional tests |
| `existence` | All short-relation, coefficient and endpoint checks and the primary integer replay for every required size |
| `horizons` | Hexagon, both Paper II odd bounds, integer grid through 256, half-step grid through 255, quadrature illustration and additional tests |
| `extra` | 26 larger odd half-step examples, ending at 2049 |
| `limit` | Both interval certificates for Paper III, four diagnostic tests and a separate check on scalar margins |
| `even` | Seven numerical diagnostics for the analytic theorem in Paper IV |
| `sparse` | Two complete interval replays for 128 continuous first deadlines and 30 clock and weight examples, clock noise costs, the exact order-23 rank check and seven diagnostics |
| `mesh` | Paper VI. All 128 logarithmic coefficients, 4032 ratio bounds, 18 earliest nominal grid endpoints checked two ways and nine diagnostics. Use `sparse` first for the underlying continuous certificates |
| `full` | All preceding computations, including the full second orbit replay and all large half-step examples |

The largest dense high-precision grid solve can use several GB of memory and take many minutes. A low-precision enclosure can be inconclusive. It cannot be accepted by interpreting a midpoint or rounding an uncertain weight to zero. The larger tests can be checked separately with `python3 code/grid_check.py --extra --case 1537`, for example. The [Lean replay](formal/README.md) is separate.

## 2. Proof of the existence theorem

The required computational statements for [Paper I](paper/paper.pdf) are in §§4, 6 and 8. We checked the transition between the two size regimes using independent formulas for $L$. With $L=\lceil\operatorname{lcm}(n,2)/4\rceil$, the first column below partitions all $n\ge3$. Use the analytic argument for $L$ at or above the threshold and the orbit calculation below it, with $n=4$ proved directly.

| Condition | Threshold for $L$ |
|---|---:|
| $3$ does not divide $n$ | 1,024 |
| $3$ divides $n$ and $4$ does not | 2,304 |
| $12$ divides $n$ | 16,384 |

**Finite orbit certificates.** Each row of [orbits.txt](data/orbits.txt) begins with the length and then lists the sample indices used in the deterministic phase construction in §4. These are character samples, not actual observation times. [check_orbits.py](code/check_orbits.py) checks the complete list of required sizes and reconstructs scores with [reference.cpp](code/reference.cpp). Its Python implementation can replace the accelerator with `--python-only`. For each length it recovers positive integers $w_j,D$ and verifies every row of the exact equality $M w=-D H$ for the divisor scores and their means. It also checks $125D>D+\sum_j w_j$. These tests certify a negative margin. The nonnegative kernel argument in the paper transfers the margin to times. For the finite computation the sums in the C++ score loop have magnitude bounded by $4n^2$ before division, within signed 64-bit arithmetic. The deterministic hash uses unsigned 64-bit wraparound by definition. Elimination and all final integer substitutions use Python integers.

**Independent recomputation.** [second_orbits.py](tests/second_orbits.py) uses a divisor tree in [libfast.cpp](code/libfast.cpp), with Eisenstein coordinates and a FLINT rational solve. It shares the certificate indices and their mathematical specification. It computes residues in a different order, uses a separate size generator, and checks all residuals and signs. Before scoring, even without reducing differences modulo six, each phase exponent is bounded in magnitude by $10\cdot 2^{\omega(n)}$ where $\omega(n)\le6$ for the sizes here. Both runs regenerated 9,040 lengths, 193,019 columns and the same score stream. The largest length is 65,532. The largest selected column count is 119. The primary integer replay needed at most 1,784 bits in $D+\sum w_j$. The smallest fraction $D/(D+\sum w_j)$ was approximately 0.00813464235624 at $n=106$.

The SHA-256 of the stream of length followed by scores in sample-major, increasing-divisor order, with single spaces and a newline after each row, was

```text
c96eb1a3e662d03c81331c17b1722d37da4ac87edc30fdd4bd42393e19fab5e6
```

**Analytic regimes.** [relations.py](code/relations.py) enumerates signed multisets only after the descent in §6. It obtains the centered totals $(4,8,20,50,190,736,2226,8086)$ in lengths 3 through 10. [coefficients.py](code/coefficients.py) interpolates the degree-bounded polynomials over the rationals, examining 41, 174 and 174 exponent patterns in the three sectors. [bounds.py](code/bounds.py) uses rational comparisons at four worst endpoints. The proof of why these finite enumerations exhaust the cases, why the remaining powers are monotone, and why negative pairing precludes separation is in the paper. No count of tested lengths proves the infinite tail.

## 3. Grid cutoffs

Each line of [integer.txt](data/integer.txt), [half.txt](data/half.txt) or [half-extra.txt](data/half-extra.txt) is $n$, followed by $h+1$ primal indices and $h$ dual indices, $h=\lfloor n/2\rfloor$. The index $j$ means time $j$ on the first grid and $j/2$ on the other two. [grid_check.py](code/grid_check.py) recomputes the probabilities from the spectrum using Arb balls, without the cosine recurrence used to find the columns. It solves for the exact normalized weights by enclosure and certifies strict positivity. It constructs a second functional and proves strict separation for **every** earlier grid point. Thus both feasibility and minimality of the last index are checked. Normalization and reflection reduce the position coordinates to sites $1,\dots,h$.

| Grid | Checked sizes | Bits in the replay |
|---|---|---:|
| Integer | 253 lengths from 3 through 256, excluding 4 | 384 |
| Half-step | All 127 odd lengths from 3 through 255 | 768 |
| Half-step | 24 selected lengths from 257 through 1025 | 1,552 |
| Half-step | 1537 | 2,550 |
| Half-step | 2049 | 3,200 |

The [CSV](data/horizons.csv) is checked against the integer certificates. The verifier also compares the terminal indices of the 153 listed odd lengths with $\lfloor(5n+4)/8\rfloor$. There is no general proof of this rounding pattern. As a conditioning check the original 1025 certificate could not be confirmed at 1,024 bits. The same list passed at 1,536 and at the default 1,552 bits. At 2049 the smallest positive weight was about $5.59\times10^{-75}$. All decisions use interval signs before conversion to display decimals.

```sh
python3 code/grid_check.py --case 6
python3 code/grid_check.py --half --case 255
python3 code/grid_check.py --extra --case 2049
```

## 4. Observation horizons and exact identities

For [Paper II](paper/time.pdf), the proofs of the profile, the Airy obstruction, the subcritical and supercritical expansions, and the even-cycle growing-horizon bound are analytic. The following checks concern explicit constants or identities.

- [time_exact.py](code/time_exact.py) checks the rational lower estimate 1.21564, the hexagon polynomial identities, positive mass intervals, nonvanishing determinant and two-point moments. The principal arccosines printed at the end are approximations.
- [slit.py](code/slit.py) uses 144-bit Arb arithmetic, composite Gauss quadrature with analytic panel and tail remainders, and a 51-dimensional enclosure solve. All dual multipliers exceed 0.005. The output interval for the improved odd lower bound was $1.2496534\pm4.15\times10^{-8}$. The weaker quoted bound 1.24965 has a strict margin. Optional odd lengths after the script name request finite lower bounds.
- [disk.py](code/disk.py) uses exact rational functions, root isolation and 192-bit Arb enclosures in the positive radial construction. For example the exponent loss in the core is below 0.0491, the truncation exponent exceeds 0.52315 and the interpolation cost exponent is below 0.4734. These inequalities leave enough room after polynomial factors for sufficiently large odd $n$. They do not specify an explicit finite crossover size.
- [Lean](formal/README.md) covers the actual matrix normalization and the exact extremal results on $C_6$. See the explicit limits of the formal proof there.

## 5. The limiting exact deadline on odd cycles

[Paper III](paper/limit.pdf) proves convergence by extracting a planar potential from admissible laws and constructing laws back from such a potential. Both directions require analysis. Section 3 permits exponentially small errors before the prescribed zeros are restored. Sections 4 and 5 prove the converse including positivity, truncation and the exact finite angular correction. The authorship and status of the two earlier preprints remain as at [the original release](https://github.com/wxhbjsdfz-cell/cycle-quantum-mixing/commit/e24bab2697a2d476d41c1e87b87dc1cf9813f4f7). The new result sharpens their odd-cycle bounds.

- [curved.py](code/curved.py) encloses the disk submean estimates with a deformed boundary and the positive combination of 361 inequalities at 144 bits. The lower bound on the secant value at $5/4$ exceeds 1.46255. Every dual multiplier exceeds 0.00096. The value $1.2497923256385\pm4.24\times10^{-14}$ encloses the **dual certificate**, not the unknown limit itself. Paper III §8 bounds the quadrature errors and proves why each inequality is necessary.
- [periodic.py](code/periodic.py) verifies the explicit periodic example at 1.249799 using 208-bit Arb. The inputs are integral coefficients scaled by $10^{-12}$. The enclosed Fourier coefficients through order 5,400, uniform tail estimates, Bernstein coefficients on 33 accepted radial intervals, and angular derivative bounds certify the horizontal maximum condition on a continuum. Splits in the log mark inconclusive parent intervals that were replaced by verified children. Sections 6 and 7 show how the checks control the unbounded domain. The program also checks the interpolation and correction constants of §§2 and 5.
- [limit_checks.py](tests/limit_checks.py) tests the two printed coefficient tables, compares the complex formula with the Fourier series and checks a loss of the required sign when the same coefficients are used at 1.249789. It integrates in boundary angle and solves a primal system independently. In development, using one 100-point floating-point panel for the log-angle tail produced an offset of about $6\times10^{-13}$ relative to the dual. Computing those weights at high precision removed the discrepancy. The distributed test uses composite 16-point quadrature with 44 and 88 panels. Both gave 1.249792325638516 to the displayed precision. These diagnostics provide no rigorous bound.
- An additional standalone check, [strip_margins.py](tests/strip_margins.py), repeats the scalar inequalities used for the smoothing loss, strip widths, bounds on analytic functions, contraction and quadrature errors at 160 bits. Since version 1.2 the replay runs this check in both `limit` and `full` modes. It verifies numerical margins after the analytic reductions in the text.
- [Odd.lean](formal/CycleMixing/Odd.lean) proves the equivalence with the matrix condition for odd cycles, a finite dual implication and two scalar implications with explicit inputs. The proofs of convergence and the interval algorithms require independent review.

The bound $1.249792<\gamma\le1.249799$ applies to the limit along odd sizes. It provides no universal bound for each finite deadline and does not prove the half-step conjecture.

```sh
python3 verify.py limit
```

## 6. Polynomial lower bound for the even-cycle horizon

[Paper IV](paper/even.pdf) proves an analytic bound on the optimal error throughout $1\le A\le c n^{1/7}$ and deduces $T_n=\Omega(n^{8/7})$. Its constants are existential. The proof uses two estimates on the same observation law. Each can be wrong if the interference signs or normalizations are changed. In particular §8 proves that the weighted diagonal alone can be negative. The two-grid interpolation and phase information are essential to this argument.

[even_checks.py](tests/even_checks.py) makes seven floating-point checks. They include matrix exponentials at even sizes 4 to 48 on a selected list, signed Bessel pairs, the two angular grids, a Gaussian projection compared with a discrete Fourier transform of the weighted integrand, and a double angular integral compared with a Bessel sum. The normalized leading-term checks cover eight cases with $n=16384,65538$. The largest discrepancy was approximately 0.011754 on the scale defined in §8. A deliberately chosen phase at $n=65536$ gives a negative diagonal of approximately $-0.639$. No finite-size optimum or uniform error bound follows from these diagnostics.

[Even.lean](formal/CycleMixing/Even.lean) checks the exact two-grid condition for real arguments, the two total variation estimates directly from matrix probabilities, the kernel factors at each nonnegative Fourier index, a phase inequality and the diagonal rearrangement. The contour estimates and asymptotic conclusion are outside the formalization.

```sh
python3 verify.py even
```

## 7. Support size, clocks and continuous deadlines

[Paper V](paper/sparse.pdf) proves the neighborhood threshold, the density formula, the clock assertions and the general first variation argument analytically. [velocities.py](code/velocities.py) verifies the example of rank loss at order 23 exactly, using a determinant expansion in the cyclotomic quotient ring. The full quadratic-phase velocity matrix has rank ten despite eleven independent gaps. The example is illustrative and the proof of the threshold does not assume full rank at zero.

The proof of Theorem 7.2 uses integer centers in [orders 3–161](data/odd-003-161.txt), [163–215](data/odd-163-215.txt) and [217–257](data/odd-217-257.txt). Each row has $n$ followed by $h=(n-1)/2$ integers. Divide the latter by $2^{4n+144}$, in order of positive times and then all weights except the final one. Insert zero as first time at $n\equiv1\bmod 4$. Recover the final weight by subtraction from one. The solution is the unique root in the cube of radius $2^{-4n-96}$ about this center. The [summary table](data/deadlines.csv) records rounded deadlines, masses and absolute error slopes to relative error below $10^{-18}$. The [clock examples](data/clocks.txt) are described separately in §8.1. Their zero-mean and regularity checks make no assertion about earliest time.

1. [contacts.py](code/contacts.py) uses $6n+240$ bits for the sine-pair response, the inverse derivative at the dyadic center and a contraction bound. It uses the **maximum absolute row sum** for the change of the inverse. A preliminary development estimate based on the largest entry alone did not justify the operator bound. It was replaced before release, and all systems were checked again. For first deadlines the inverse norm is below $10^{41}$, the contraction factor below $10^{-20}$ and the displacement below $10^{-8}$ cube radii. The supporting test in squared time is factored using its proved zeros. The derivative tail bounds of §8.3 and 14,883 accepted intervals certify signs, with minimum recorded lower margin above $10^{-18}$.
2. [site_certificates.py](tests/site_certificates.py) reads the inputs anew and uses $6n+288$ bits. It forms amplitudes in position coordinates, checks the whole interval Jacobian and solves the dual equations by preconditioning. A different Taylor computation and a direct check of derivatives near contacts and values between contacts pass on 239,249 intervals. It independently checks the terminal time, classes and error slope. Both programs use Arb via python-flint. The two implementations do not constitute independent verification of the arithmetic library.
3. [clocks.py](code/clocks.py) displays individual laws and checks three types of constrained mixtures at each of the ten odd primes through 31. It also displays the enclosed times and weights of a requested earliest law. [sparse_checks.py](tests/sparse_checks.py) compares the branch derivative at different orders, tests the rank deficiency and its removal at a perturbed response, rejects damaged certificates, tests the cosine power sums and compares local variations against direct matrix exponentials on four small cycles. Two further diagnostics test the timing noise expansion with centered symmetric and asymmetric laws at lengths 3, 5, 7, 9 and 11, and test the Bessel series against angular sums. Those seven diagnostics do not prove the analytic theorems.

**Timing noise.** In §9 of Paper V, [jitter.csv](data/jitter.csv) records the variance coefficient, the cost of shifting the lower endpoint and the signed residual in (9.3). For all 128 lengths each is checked by the first verifier using the derivatives of the rigorously bounded Taylor polynomial and by the second using first and second time derivatives of amplitudes from nearest-neighbor evolution. Both check the signs and two finite exponential envelopes before rounding. Both check relative error below $10^{-18}$ for nonzero table entries and exact zeros for absent endpoint costs. The residual for 257 has magnitude below $2\cdot10^{-49}$. It cannot be recovered from the rounded component values. Proposition 9.2 gives a separate analytic error bound. It leaves the sign at larger lengths open.

```sh
python3 verify.py sparse
python3 code/clocks.py --first 7
python3 code/clocks.py --prime 7
python3 code/contacts.py 3 7 25 257
python3 tests/site_certificates.py 3 7 25 257
```

The contact test proves optimality against all Borel time laws. It uses compact interval enclosures, not a time mesh. The [Lean contact lemma](formal/CycleMixing/Contact.lean) formalizes this implication under explicit hypotheses. [SmallOdd](formal/CycleMixing/SmallOdd.lean) verifies all the required facts directly on $C_3$ and $C_5$, with no external interval inputs. [Chirp](formal/CycleMixing/Chirp.lean) and [Rigidity](formal/CycleMixing/Rigidity.lean) check the angular derivative and the exact squarefree criterion for its kernel. The assembly of the branches, the density, the sensitivity formulas and the interval calculations are not formalized.

### 7.1. Exact rounding and the limit for dense clocks

Paper VI uses three distinct forms of verification.

- [The seven-cycle theorem](formal/CycleMixing/Seven.lean) proves the direct rounding failure at step $1/21$ entirely in Lean, including existence on the two larger windows and impossibility on the two smaller ones. The theorem uses times $j/42$ as witnesses for continuous feasibility and to bound a test throughout an interval. Its claim about optimal index 41 concerns the grid $j/21$ including zero.
- [The first calculation](code/mesh.py) encloses $C_n(0,0)$ from the root cubes of Paper V. It computes each positive interior curvature in squared time and checks adjacent Farey fractions about each of 4032 ratios. [The site calculation](tests/mesh_sites.py) uses a common continued-fraction prefix of exact rational endpoints, different response coordinates and independent derivative formulas. Both use the same input centers and Arb. Run the full Paper V checks to justify those centers, contact hypotheses and clock-noise coefficients. [The table](data/overshoot.csv) is accurate to relative error below $10^{-18}$ for all 126 positive entries. The first two are exactly zero. A denominator exclusion through $10^{14}$ cannot establish irrationality.
- [The 18 prefixes](data/mesh.txt) are given by length, frequency, twice the shift, twice the noise size in ticks, direct index and the basis indices. Equal binary noise is used when present. The last index is the claimed optimum. The spectral inverse check verifies both the direct index and the first feasible index. An independent [integer and rational program](tests/mesh_integer.py) discards the direct index. It uses counts of walks, degree 144, $t\le10$, absolute error at most $2\cdot10^{-40}$ per site and an exact inverse of the rational approximation. Across 4158 earlier ticks its perturbation factor is below $10^{-30}$, with certified weights and separation gaps above $0.00008635$. This program requires no third-party packages.

The additional [nine tests](tests/mesh_checks.py) check limiting profiles, explicit response matrices, a deliberately shortened list, the phase averages, a radial identity and filter behavior by floating point or negative testing. The two time scales in the paper require analytic arguments. For fixed length the mesh threshold and the counting laws assume regular contacts, verified on odd lengths 3 through 257. For growing length the transfer in Sections 7–9 instead uses the variational theorem and estimates in Paper III. It provides no numerical threshold in $n$. These general arguments are outside Lean.

```sh
python3 verify.py sparse
python3 verify.py mesh
python3 tests/mesh_integer.py
```

## 8. Cross-checks and figures

[checks.py](tests/checks.py) runs nine tests. It compares the exponential of an explicitly built adjacency matrix with the spectral modes and winding sums, checks the four- and six-site examples, checks grid conventions, rejects deliberately bad primal, dual and orbit certificates, compares orbit scores with pairwise cosines, searches short relations via direct cyclotomic remainders, expands a small Laurent polynomial by convolution, integrates the slit problem in the boundary angle, and samples the complex inequality used in the disk proof. The last two checks are diagnostics independent of the certified arithmetic. Small cyclotomic enumerations test the bounds on a sample and do not replace the descent.

[readout.py](code/readout.py) uses two quadrature orders, with an additional parametrization at small sizes. The 32 rows in [protocols.csv](data/protocols.csv) are numerical illustrations. The maximum recorded pre-normalization mass error is below $8.0\times10^{-13}$ and the maximum refinement change in $\ell^1$ below $8.8\times10^{-13}$. These are observations, not interval error bounds. The plot of integer horizons is based on certified data.

```sh
python3 tests/checks.py -v
python3 code/readout.py --all
python3 code/plot_grid.py
python3 code/plot_time.py
python3 code/plot_sparse.py
python3 code/plot_mesh.py
bash paper/build.sh
```

To generate the numerical table afresh in place, use `python3 code/readout.py --regenerate`. The plot scripts regenerate their respective figures and the integer plot script rewrites the summary CSV. The papers use the included vector figures. Tectonic 0.17.0 in deterministic mode compiled twelve PDFs. The build checks for unresolved references, missing glyphs and overflowing boxes. PDF checks included rendering all pages, checking author metadata and embedded fonts, and inspecting the formulas, figures, margins and hyperlinks.

### 8.1. Offline guide

Open [reader.html](reader.html) from an extracted copy of the repository. The [generator](code/reader.py) uses only the standard library to combine the [template](code/reader.html.in), the original dyadic centers, the finite horizon tables and the rounded probability record from Paper VI. It forms the last weight before rounding. It does not access a network or change the scientific inputs. The page uses direct real and imaginary parts of the finite Fourier sum for the plots. All decimal displays are illustrative.

Run `python3 code/reader.py --check` to compare the generated bytes to the included page, check its local anchors and links, and run additional floating point diagnostics with NumPy. The latter recompute 128 position laws by inverse FFT and test the seven-cycle grid. Use `python3 code/reader.py` to rebuild the page in place. These presentation checks are separate from `verify.py full` and the Lean replay. Version 1.4.1 updates documentation, adds the reader and leaves the six studies, data and proof programs of [1.4.0](https://github.com/wxhbjsdfz-cell/cycle-quantum-mixing/commit/3ef7585a8eb6dfc0b5b7a64c2f7bfe56c7c0a8a5) unchanged.

## 9. Optional search procedures

The search procedures may fail or produce different bases. A solution becomes a certificate only after the corresponding independent check. Use fresh filenames for search outputs.

```sh
python3 code/grid_search.py trial-integer.txt 6 12 21
python3 code/grid_check.py --data trial-integer.txt
python3 code/grid_search.py trial-half.txt 21 65 --half --precision 384
python3 code/grid_check.py --half --data trial-half.txt
python3 code/half_search.py trial-spread.txt 65 129 --bits 256
python3 code/grid_check.py --half --data trial-spread.txt
```

For the integer orbit search on Linux, compile a shared library as below. On macOS use `-dynamiclib` in place of `-shared`. The search uses approximate linear programming and an exact residual check.

```sh
c++ -O3 -std=c++17 -fPIC -shared code/libfast.cpp -o ./orbit-scores.so
python3 code/discover.py ./orbit-scores.so --start 3 --stop 60 --output trial-seeds.txt
```

The canonical complete seed file is [data/orbits.txt](data/orbits.txt). For a slow check of a single case without compiling any C++ code run `python3 code/check_orbits.py --python-only --case 60`.

The optional [periodic search](code/periodic_search.py) prints candidates for Paper III. Its rounded coefficients were compared against the printed table. Different solver versions may make different choices. Neither sign verification nor replay invokes this search.

```sh
python3 code/periodic_search.py
```

For Paper V, [contact_search.py](code/contact_search.py) starts from short decimal seeds and extrapolates within a residue class modulo four. Starting over for both classes reproduced the integer rows for 255 and 257 byte for byte. The other modes try a discrete linear program and then a continuous root solve, or a multistart search with fixed weights. Their output may differ between platforms. Search does not overwrite the checked-in tables.

```sh
python3 code/contact_search.py 31
python3 code/contact_search.py 7 --kind step
python3 code/contact_search.py 7 --kind shift
python3 code/contact_search.py 7 --kind equal
```

## 10. What is left for review

The source code is open for inspection and the implementations have no machine-checked correctness proof. The long analytic arguments and their interfaces with the finite tables need independent expert review. The minimum support theorem of Paper I assumes algebraic times. Paper V proves a different threshold for covering a neighborhood. Its unrestricted continuous deadline table stops at 257 for odd lengths. The integer and half-step results on their own do not certify a continuous optimum. The six-site result makes this distinction explicit. The analysis assumes a single excitation, exact unitary evolution, localized input and one final measurement. It makes no assumption that a physical instrument can realize transcendental weights exactly.

**中文摘要**　完整运行的原始输出见 [replay.txt](data/replay.txt)。主定理的有限部分由两套算法独立重算，其余环长由统一的解析估计和有限有理数表处理。网格实例有原始正权重和对偶严格分离两侧的区间证书。第二篇的两个奇环常数含严格的区间算术核验，图中观测方案只提供浮点示例。Lean 范围见[单独说明](formal/README.md)。第三篇证明了奇环最早时间按环长归一化后收敛。第三篇的两项区间核验与四项独立诊断可用 `python3 verify.py limit` 复现。第四篇为解析证明，`python3 verify.py even` 可重跑七项浮点诊断。第五篇的两套区间程序使用不同坐标和不同符号检验，在全部 128 个奇环上认证了连续时间最早解及误差斜率，并核验 30 个受限时钟实例。三环和五环的最早时间与唯一性还有独立的 Lean 证明。两套程序分别由平移多项式和位置振幅的导数验证了抖动系数与微小差值的符号。执行 `python3 verify.py sparse` 即可复现。第六篇另用 `python3 verify.py mesh` 核对 128 个对数系数、4032 个比值的分母界和 18 个时钟实例。纯有理数方法独立核验了全部 4158 个较早格点，七环取整反例另有完整 Lean 证明。一般网格定理、计数律和稠密时钟下的极限由解析论证给出。可另用 `python3 code/reader.py --check` 核对离线交互导读、链接和独立的浮点演示。尚待解决的有素数阶仅要求均匀时的最小点数、奇环有限表能否推广、极限常数的闭式与收敛速度、偶环匹配上界及半步取整式的一般证明。
