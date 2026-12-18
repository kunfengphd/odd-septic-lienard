# Limit cycles and folds in a class of odd polynomial Liénard systems

**Kun Feng** · Beijing University of Chemical Technology  
kunfengphd@gmail.com · T3.5R · 18 December 2026

[LaTeX manuscript](main.tex) · [Lean sources](lean/) · [Reference arcs](arc-check/arcs.csv) · [New axiom checks](audit/closure-axioms.csv) · [Checksums](SHA256SUMS)

After a bearing repair, can an impact still trigger sustained vibration at large amplitude? The mathematical analysis distinguishes a fold of limit cycles from the basin boundary that determines access to the outer cycle. For a class of odd polynomial Liénard systems it gives a sharp count at arbitrary positive damping strength, a global fold criterion, moment bounds and boundary asymptotics.

The rotor example uses a synthetic two-mode model at 8,000 rpm. With identical linear damping and a post-impact modal speed of 12 mm/s, two choices of nonlinear damping give window peaks of 42–44 μm and at most 10 μm. These predictions hold under the specified load and parameter bounds. They are not measurements or operational alarm thresholds.

## 论文与验证范围

本稿从旋转机械轴承修复后的振动风险出发，区分大幅振荡何时存在和哪些初始状态会触发振荡。数学结论针对满足文中三阶导数条件的奇多项式 Liénard 系统。受迫两模态算例给出规定参数与载荷条件下的预测，未使用真实设备试验数据。

本目录含 516 个 Lean 模块及三份审计用 Lean 文件。主核查程序覆盖 471 个模块，其中理论部分涉及 300 个。本次新增 47 个模块，核查了 224 条不同声明的公理依赖。本轮对 395 个模块执行了 Lean 内核重放，共 8474 个内核条目。另 76 个逐弧 Taylor 证明沿用之前已编译的同版模块，核对了源码，并逐一复核定理类型和公理依赖。下方提供包括这 76 个模块在内的完整重放命令。验证范围以表中定理及其参数条件为准。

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

The full project contains 516 Lean modules and three additional audit sources. The primary build uses 471 modules. The remaining files retain earlier arguments and independent checks. This revision adds 47 modules. The [axiom inventory](audit/closure-axioms.csv) covers 224 new theorems and 76 existing path certificates. The [analytical](audit/closure-theory.log) and [rotor](audit/closure-rotor.log) logs report kernel replay of the additions against previously compiled dependencies. The base logs cover [analysis](audit/base-analytic.log), [integer records](audit/base-numbers.log), [Taylor arithmetic](audit/base-jets.log) and [mechanics](audit/base-mechanics.log). This run replayed 395 modules and 8474 kernel entries. For the other 76 modules, we matched the unchanged sources to the earlier build and rechecked the exact theorem types and axiom dependencies of every [Taylor path](audit/base-paths.plan). The full replay command below includes a fresh kernel replay of those paths. The source statements specify the scope. The paper and the formalization sometimes use different arguments.

The release result concerns separate constant-speed tests. The rotor examples use a prescribed second-mode state at impact and a bound on each residual force. The equivalent eccentricities of about 1.102 and 0.881 μm refer to the second mode. The former requires matched modal forces within the residual budget. The latter permits an independent first-mode load of absolute value at most 0.0001. Neither value is a shaft tolerance. The approximately 7 nm budget for a first-mode synchronous force in the original coordinates remains unchanged.

## Quick checks

Run from this directory with Python 3.11 or later. Preserve the original line endings for the hash checks.

```
python -B check_nonics.py
python -B check_arcs.py
cd lean
python -B check_frontier.py --manifest-only
python -B replay_expansion.py --generators-only
```

These commands check rational arithmetic, event summaries against the integer records, file hashes, the dependency plan and polynomial generation. The first two radius columns in the [arc table](arc-check/arcs.csv) are scaled by 10^8. Event enclosures are scaled by 2^160. The packed steps are embedded in the CertBlock modules.

## Lean build

Use Lean 4.34.0-rc2 as pinned in [lean-toolchain](lean/lean-toolchain) and the Mathlib revision in [lakefile.toml](lean/lakefile.toml). In the `lean` directory run

```
lake update
lake exe cache get
lake env python -B check_frontier.py --theory
lake env python -B replay_expansion.py
lake env python -B check_frontier.py
lake env python -B replay_expansion.py --all
```

The first Python command builds the selected analytical modules. The second replays both groups of analytical modules using Lean's kernel. The third includes the packed integer certificates and the forced rotor theorem. The fourth replays the entire primary build in seven groups. These checks take substantial time and disk space. For a fresh run select the same empty build directory with `--build` for the four Python commands. The three additional audit sources are in [audit](audit/).

## Contributions

The author formulated the research questions from rotor dynamics, identified the connection with the second part of Hilbert's sixteenth problem, set the research direction and posed questions at successive stages. AI tools assisted with mathematical analysis, computations, formalization and manuscript preparation. The author takes responsibility for the content of the paper.
