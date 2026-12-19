# Limit cycles and folds in a class of odd polynomial Liénard systems

**Kun Feng** · Beijing University of Chemical Technology  
kunfengphd@gmail.com · T3.5R · 19 December 2026

[LaTeX manuscript](main.tex) · [Lean sources](lean/) · [Reference arcs](arc-check/arcs.csv) · [Statement guide](audit/correspondence.md) · [Axiom inventory](audit/all-axioms.csv) · [Checksums](SHA256SUMS)

After a bearing repair, can an impact still trigger sustained vibration at large amplitude? The mathematical analysis distinguishes a fold of limit cycles from the basin boundary that determines access to the outer cycle. For a class of odd polynomial Liénard systems it gives a sharp count at arbitrary positive damping strength, a global fold criterion, moment bounds and boundary asymptotics.

The rotor example uses a synthetic two-mode model at 8,000 rpm. With identical linear damping and a post-impact modal speed of 12 mm/s, two choices of nonlinear damping give window peaks of 42–44 μm and at most 10 μm. These predictions hold under the specified load and parameter bounds. They are not measurements or operational alarm thresholds.

## 论文与验证范围

本稿从旋转机械轴承修复后的振动风险出发，区分大幅振荡何时存在和哪些初始状态会触发振荡。数学结论针对满足文中三阶导数条件的奇多项式 Liénard 系统。受迫两模态算例给出规定参数与载荷条件下的预测，未使用真实设备试验数据。

[中文逐项核查](audit/verification-zh.md) · [英文逐项核查](audit/correspondence.md) · [声明索引](audit/claims.csv) · [Lean 类型及公理输出](audit/Claims.log)

正文的 12 个编号结果和注记 9.3 均已逐条核对。索引覆盖 97 条声明。论文与 Lean 命题之间的对应关系经逐项审读核对。Lean 内核检查形式命题及其证明。形式化证明有时使用与正文不同的中间估计。

全部 516 个项目模块均已从源码编译并完成内核重放，共记录 17,548 个模块声明条目。先在空目录编译 471 个主模块，再核对其依赖签名并从源码编译 45 个补充模块。两批均使用固定版本的 Mathlib 缓存。另有 5 份补充证明文件位于 `audit/`，独立编译和重放，共 131 条记录。库内有 31 个编译器生成的递归辅助定义，补充文件另有 1 个。Lean 跳过这些辅助定义，所有定理均标为 `safe`。76 条参考弧覆盖 15,337 个积分步。

[主编译顺序](audit/build.csv) · [补充编译顺序](audit/supplement-build.csv) · [补充内核重放](audit/supplement.log) · [逐弧重放](audit/base-paths.log) · [补充论文证明](audit/paper-replay.log) · [全部内核条目](audit/all-constants.csv)

- 第 5 节证明了归一化矩界严格低于原始矩界。两者随阶数严格递增，都趋于双重极限环的峰值平方。
- 第 7 节证明了九次临界射线的负修正项。在任意固定正阻尼强度下，若 A 充分小，临界射线上所有正 c 均无环。
- 第 8 节从释放轨道确定阈值的下确界，证明单侧二次律、梯度的局部 Lipschitz 连续性和 Hessian 跳跃。新增的第 8.2 节用同一条不稳定极限环在两个截面上的交点，区分临界释放位移和临界冲击速度。新增严格结论 $J_{\rm in}>\omega_1 Q_{\rm in}$。结论适用于该单模态模型的独立定速试验。
- 第 9 节保留原坐标下约 7 nm 的第一模态偏心预算。同步平移算例给出的 1.10 至 1.11 μm 和 0.88 至 0.89 μm 都是第二模态等效偏心。两个算例均指定冲击时的第二模态初态。前者要求两模态力配平至规定残差，后者允许独立的第一模态载荷。上述量级不能直接用作轴偏心容差。

In the autonomous model, a release from rest and an impact at the axis reach the same repelling cycle at different intercepts. Proposition 8.2 now proves that the critical impact speed strictly exceeds the natural angular frequency times the critical release displacement. The forced two-mode calculation certifies speed bands for the specified initial data.

The two tests now have a single [mechanical-coordinate theorem](audit/PaperImpact.lean#L327). The [sampling estimate](audit/RotorAdd.lean#L343) controls the difference between the continuous peak and the reconstructed modal peak. With samples covering the window to within 0.5 ms and reconstruction error at most 6 μm, the small responses give readings at most 16 μm and the large response gives a reading above 26 μm. The prescribed initial states and impact bands still apply. The [optional numerical probe](audit/impact_probe.py) is a floating-point check of the autonomous model only.

新版直接用机械坐标表述两种试验的三类结局。150 ms 闭窗内每一时刻距离最近采样点不超过 0.5 ms、第一模态位移重构误差不超过 6 μm 时，定理 9.1 中的小响应观测峰值至多 16 μm，大响应观测峰值严格超过 26 μm。该结论不适用于未分离模态的混合探头读数。核查程序还会检查[整篇正文及辅助证明记录](audit/paper.sha256)，包括定理环境之外的假设。

## Building the paper

The figures and bibliography are embedded in `main.tex`. Run this command three times in this directory.

```
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

## Formal statements

The [statement guide](audit/correspondence.md) relates the twelve numbered mathematical results and the final remark to the formal development. [Claims.lean](audit/Claims.lean) displays 97 types and checks their axiom dependencies in one environment. Its [output](audit/Claims.log) includes the key definitions. The [index](audit/claims.csv) associates the names with hashes of the corresponding LaTeX blocks. Review of the translation into mathematical propositions remains a separate task from kernel checking. The original [twenty-entry audit](audit/Paper.lean) is retained for reproducibility.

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
| Strict comparison of the two intercepts | [PaperImpact](audit/PaperImpact.lean) | `Rotor.Release.impact_gt_release` |
| Two-cycle attainment, slope of the boundary, stability and boundedness | [PaperGlobal](audit/PaperGlobal.lean) | `Rotor.DGlobal.sharp_two`, `Rotor.DGlobal.Bstar_slope`, `Rotor.DGlobal.coeff.forward_bounded` |
| Physical slopes, scaling and drift in the paper's coordinates | [PaperAnalysis](audit/PaperAnalysis.lean) | `Rotor.PaperAnalysis.fold_slopes`, `Rotor.PaperAnalysis.septic_scaling`, `Rotor.PaperAnalysis.septic_drift` |
| Large releases and active determinant | [PaperRelease](audit/PaperRelease.lean) | `Rotor.Release.high_release`, `Rotor.Release.septic_active_limit` |
| Well-posedness for every initial speed, arithmetic and synchronous perturbations | [RotorAdd](audit/RotorAdd.lean) | `Rotor.Supplement.forward`, `Rotor.Supplement.forward_sync`, `Rotor.Supplement.first_variation` |

## Build and replay records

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
| [Additional modules](audit/supplement.log) | 45 | 958 |
| **Project total** | **516** | **17,548** |

The additional [45 modules](audit/supplement-build.csv) were compiled after checking the primary inputs, without reusing a previous build of those 45 modules. The [joint import](audit/supplement.json) checks the [declarations](audit/all-constants.csv) across the library. The [named axiom checks](audit/all-axioms.csv) cover 7,013 distinct names. [Object digests](audit/all-objects.csv) include the available private and server parts. All declared theorem dependencies checked here are contained in propositional extensionality, classical choice and quotient soundness.

The [five additional files](audit/paper-build.csv) proving paper-specific consequences depend on the primary graph and have a [separate replay](audit/paper-replay.log) listing 131 entries. Neither those proofs nor the audit drivers are included in the 516 modules in `lean/`.

The counts in the replay logs are input entries per module. The library has 17,522 distinct names. The 26 repeated entries arise from equation theorems. In Lean 4.34.0-rc2 the replay procedure reuses duplicate theorems with matching signatures and skips compiler-generated partial recursion helpers. There are 31 such helpers in the library and one in the five extra files. All 14,587 theorem entries in the library and every theorem in the extra files are marked `safe`. These counts include automatically generated lemmas.

The release result concerns separate constant-speed tests. The rotor examples use a prescribed second-mode state at impact and a bound on each residual force. The equivalent eccentricities of about 1.102 and 0.881 μm refer to the second mode. The former requires matched modal forces within the residual budget. The latter permits an independent first-mode load of absolute value at most 0.0001. Neither value is a shaft tolerance. The approximately 7 nm budget for a first-mode synchronous force in the original coordinates remains unchanged.

## Quick checks

Run from this directory with Python 3.11 or later. Preserve the original line endings for the hash checks.

```
python -B audit/check_run.py
python -B audit/check_remaining_records.py
python -B audit/check_paper.py
python -B check_septic.py
python -B check_nonics.py
python -B check_arcs.py
cd lean
python -B check_frontier.py --manifest-only
python -B replay_expansion.py --generators-only
```

The first three commands compare the recorded build and replay inventories with the dependencies, source digests and indexed paper blocks. They perform no compilation. The remaining commands check rational arithmetic, event summaries against the integer records, file hashes, the dependency plan and polynomial generation. The first two radius columns in the [arc table](arc-check/arcs.csv) are scaled by 10^8. Event enclosures are scaled by 2^160. The packed steps are embedded in the CertBlock modules.

## Lean build

Use Lean 4.34.0-rc2 as pinned in [lean-toolchain](lean/lean-toolchain) and the Mathlib revision in [lakefile.toml](lean/lakefile.toml). In the `lean` directory run

```
lake update
lake exe cache get
lake env python -B check_frontier.py --build ../fresh-build
lake env python -B replay_expansion.py --all --build ../fresh-build
lake env python -B check_remaining.py --base ../fresh-build --out ../supplement-build
lake env python -B audit_remaining.py --base ../fresh-build --out ../supplement-build
lake env python -B ../audit/check_paper.py --base ../fresh-build --out ../paper-build
```

Use unused output paths. The primary build and seven replay groups cover the 471 modules including the Taylor paths. The next two commands build the remaining 45 modules, replay them and check the combined library. The last command builds and replays the five files in the [audit directory](audit/) and checks the indexed declarations together. The initial build may take several hours. The run uses the pinned toolchain and external dependencies. The digests describe the recorded build and may differ on another platform.

## Contributions

The author formulated the research questions from rotor dynamics, identified the connection with the second part of Hilbert's sixteenth problem, set the research direction and posed questions at successive stages. AI tools assisted with mathematical analysis, computations, formalization and manuscript preparation. The author takes responsibility for the content of the paper.
