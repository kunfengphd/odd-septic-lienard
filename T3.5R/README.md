# Limit cycles and folds in a class of odd polynomial Liénard systems

**Kun Feng** · Beijing University of Chemical Technology  
kunfengphd@gmail.com · T3.5R · 18 December 2026

[LaTeX manuscript](main.tex) · [Lean sources](lean/) · [Reference arcs](arc-check/arcs.csv) · [Axiom inventory](audit/axioms.csv) · [Checksums](SHA256SUMS)

After a bearing repair, can an impact still trigger sustained vibration at large amplitude? The mathematical analysis distinguishes a fold of limit cycles from the basin boundary that determines access to the outer cycle. For a class of odd polynomial Liénard systems it gives a sharp count at arbitrary positive damping strength, a global fold criterion, moment bounds and boundary asymptotics.

The rotor example uses a synthetic two-mode model at 8,000 rpm. With identical linear damping and a post-impact modal speed of 12 mm/s, two choices of nonlinear damping give window peaks of 42–44 μm and at most 10 μm. These predictions hold under the specified load and parameter bounds. They are not measurements or operational alarm thresholds.

## 论文与验证范围

本稿从旋转机械轴承修复后的振动风险出发，区分大幅振荡何时存在和哪些初始状态会触发振荡。数学结论针对满足文中三阶导数条件的奇多项式 Liénard 系统。受迫两模态算例给出规定参数与载荷条件下的预测，未使用真实设备试验数据。

论文表中 20 个主要声明已在同一 Lean 环境中核查。由它们及配套核查入口引入的 471 个项目模块，均在空目录中从源码编译通过，未复用旧项目编译产物。本次使用指定的 Lean 工具链和 Mathlib 依赖缓存。471 个模块均已完成 Lean 内核重放，覆盖 76 条参考弧的 15,337 个积分步。

[编译顺序与摘要](audit/build.csv) · [逐弧重放记录](audit/base-paths.log) · [对象比对](audit/path-objects.csv) · [公理清单](audit/axioms.csv) · [主声明核查](audit/Paper.log)

全库保留 516 个 Lean 模块及三份独立审计源码。其余 45 个模块用于其他推导和独立检查，不计入本次 471 个模块。形式化范围由下表所引定理的具体假设与结论确定。工程预测仍需独立试验验证。

- 第 5 节证明了归一化矩界严格低于原始矩界。两者随阶数严格递增，都趋于双重极限环的峰值平方。
- 第 7 节证明了九次临界射线的负修正项。在任意固定正阻尼强度下，若 A 充分小，临界射线上所有正 c 均无环。
- 第 8 节从释放轨道确定阈值的下确界，证明单侧二次律、梯度的局部 Lipschitz 连续性和 Hessian 跳跃。新增的第 8.2 节用同一条不稳定极限环在两个截面上的交点，区分临界释放位移和临界冲击速度。结论适用于独立定速试验。
- 第 9 节保留原坐标下约 7 nm 的第一模态偏心预算。同步平移算例给出的 1.10 至 1.11 μm 和 0.88 至 0.89 μm 都是第二模态等效偏心。两个算例均指定冲击时的第二模态初态。前者要求两模态力配平至规定残差，后者允许独立的第一模态载荷。上述量级不能直接用作轴偏心容差。

## Building the paper

The figures and bibliography are embedded in `main.tex`. Run this command three times in this directory.

```
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

## Formal statements

[Paper.lean](audit/Paper.lean) imports the main results into one environment. Its [log](audit/Paper.log) lists the axiom dependencies of the 20 declarations in the manuscript table.

| Subject | Source | Declaration |
| --- | --- | --- |
| Global diagram | [DTheorem](lean/DTheorem.lean) | `Rotor.DGlobal.global_diagram` |
| Basins | [BasinTheorem](lean/BasinTheorem.lean) | `Rotor.DGlobal.physical_frontier` |
| Half-orbit endpoints, continuity and monotonicity | [EndExtraResult](lean/EndExtraResult.lean) | `Rotor.EndTrace.shooting` |
| Peak branches, strict monotonicity and coalescence | [PeakExtraComplete](lean/PeakExtraComplete.lean) | `Rotor.DGlobal.peak_theorem` |
| Analyticity including the damping strength | [JointExtra](lean/JointExtra.lean) | `Rotor.FoldChart.positive`, `Rotor.FoldChart.negative` |
| Two probability laws, strict comparison and convergence | [MomentExtraComplete](lean/MomentExtraComplete.lean) | `Rotor.MGrad.section_five_complete` |
| Boundary regularity | [D3Global](lean/D3Global.lean) | `Rotor.WLead.appendix_D3` |
| Next coefficient | [D3Expansion](lean/D3Expansion.lean) | `Rotor.WLead.refined_D3` |
| Three simple cycles | [MMomentContinuation](lean/MMomentContinuation.lean) | `Rotor.WLead.analytic_three` |
| Lowest coefficient, regularity and sharpness | [FoldExtraResult](lean/FoldExtraResult.lean) | `Rotor.WLead.section_six` |
| Weak septic saddle | [SepticSaddle](lean/SepticSaddle.lean) | `Rotor.Joint.theorem_seven`, `Rotor.Joint.open_saddle` |
| Ninth-degree correction and ray classification | [NonicExtraResult](lean/NonicExtraResult.lean) | `Rotor.Ninth.uniform_correction`, `Rotor.Ninth.critical_ray`, `Rotor.Ninth.classified_rays` |
| Positive releases and monotonicity | [ReleaseExtraGlobal](lean/ReleaseExtraGlobal.lean) | `Rotor.Release.physical_test`, `Rotor.Release.speed_strict` |
| Release threshold | [ReleaseExtraTheorem](lean/ReleaseExtraTheorem.lean) | `Rotor.Release.theorem_eight` |
| Regularity and Hessian traces | [ReleaseJetRegular](lean/ReleaseJetRegular.lean) | `Rotor.ReleaseJet.Regular` |
| Displacement and speed tests of one repelling cycle | [ReleaseExtraImpact](lean/ReleaseExtraImpact.lean) | `Rotor.Release.two_tests` |
| 76 arcs, 15,337 steps and forced responses | [JoinAll](lean/JoinAll.lean) | `Rotor.Join.all_verified` |
| Exact types and axiom dependencies of 76 Taylor path certificates | [T35ClosurePathAudit](lean/T35ClosurePathAudit.lean) | `Rotor.Cert.Log.path_outerA_01` |
| Unforced decay in B for every initial state | [SkewExtraResult](lean/SkewExtraResult.lean) | `Rotor.Skew.arbitrary_initial` |
| Synchronous translation and matched forces | [SyncExampleResult](lean/SyncExampleResult.lean) | `Rotor.Sync.verified`, `Rotor.Sync.example_8000` |
| Independent first-mode disturbance | [SyncExampleFree](lean/SyncExampleFree.lean) | `Rotor.Sync.independent` |

All 471 local modules in the primary dependency graph were built from source in an initially empty directory. We reused the pinned Mathlib dependencies. The [build log](audit/build.log) records 471 builds and zero project cache hits. The [inventory](audit/build.csv) lists each module, its replay group and the SHA-256 digests of the source, compiled object and build log. Compiled digests document this run and can depend on the platform.

The Lean kernel replay covered all 471 modules and 16,590 declaration entries. The 76 Taylor paths were replayed in parallel with compilation. The [object comparison](audit/path-objects.csv) shows matching SHA-256 digests for the replay inputs and fresh outputs for all 76 paths and their 16 local dependencies. The other six groups used the new build directly. The path driver flushed each result to the log as it finished.

| Group | Modules | Kernel entries |
| --- | ---: | ---: |
| [Base analysis](audit/base-analytic.log) | 261 | 5,483 |
| [Integer records](audit/base-numbers.log) | 13 | 490 |
| [Taylor arithmetic](audit/base-jets.log) | 3 | 135 |
| [Taylor paths](audit/base-paths.log) | 76 | 8,116 |
| [Mechanics](audit/base-mechanics.log) | 71 | 1,695 |
| [Additional analysis](audit/closure-theory.log) | 39 | 573 |
| [Additional rotor results](audit/closure-rotor.log) | 8 | 98 |

The [axiom inventory](audit/axioms.csv) covers 5,633 distinct declarations checked by the audit roots. We loaded the 20 principal declarations together and checked their dependencies on propositional extensionality, classical choice and quotient soundness. The source statements specify the hypotheses and conclusions. The repository retains 45 further Lean modules for earlier arguments and independent checks, outside the primary graph.

The release result concerns separate constant-speed tests. The rotor examples use a prescribed second-mode state at impact and a bound on each residual force. The equivalent eccentricities of about 1.102 and 0.881 μm refer to the second mode. The former requires matched modal forces within the residual budget. The latter permits an independent first-mode load of absolute value at most 0.0001. Neither value is a shaft tolerance. The approximately 7 nm budget for a first-mode synchronous force in the original coordinates remains unchanged.

## Quick checks

Run from this directory with Python 3.11 or later. Preserve the original line endings for the hash checks.

```
python -B audit/check_run.py
python -B check_nonics.py
python -B check_arcs.py
cd lean
python -B check_frontier.py --manifest-only
python -B replay_expansion.py --generators-only
```

The first command compares the recorded build and replay inventories with the dependency graph and source digests. It performs no compilation. The remaining commands check rational arithmetic, event summaries against the integer records, file hashes, the dependency plan and polynomial generation. The first two radius columns in the [arc table](arc-check/arcs.csv) are scaled by 10^8. Event enclosures are scaled by 2^160. The packed steps are embedded in the CertBlock modules.

## Lean build

Use Lean 4.34.0-rc2 as pinned in [lean-toolchain](lean/lean-toolchain) and the Mathlib revision in [lakefile.toml](lean/lakefile.toml). In the `lean` directory run

```
lake update
lake exe cache get
lake env python -B check_frontier.py --build ../fresh-build
lake env python -B replay_expansion.py --all --build ../fresh-build
```

Use a new empty directory for `../fresh-build`. The first command after cache setup compiles all 471 modules and audits the named declarations. The second replays the seven groups, including each Taylor path. The first run can take several hours. Reusing a completed directory enables incremental builds. The three independent audit sources are in [audit](audit/).

## Contributions

The author formulated the research questions from rotor dynamics, identified the connection with the second part of Hilbert's sixteenth problem, set the research direction and posed questions at successive stages. AI tools assisted with mathematical analysis, computations, formalization and manuscript preparation. The author takes responsibility for the content of the paper.
