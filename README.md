# Limit cycles in odd polynomial Liénard systems

## T3.5R · 19 December 2026

The [current preprint and proof guide](T3.5R/README.md) cover arbitrary odd degree under a shape condition, fold geometry, release and impact thresholds, and a forced two-mode rotor at 8,000 rpm.

[LaTeX manuscript](T3.5R/main.tex) · [Lean sources](T3.5R/lean/) · [Interval certificates](T3.5R/arc-check/) · [Verification inventory](T3.5R/audit/frontier.json)

[T3.5R 论文与验证说明](T3.5R/README.md) 说明从极限环理论到转子试验的推导、两个同步载荷算例的适用条件和 Lean 核查范围。

All 516 modules in the T3.5R Lean library have been built from source and replayed by the kernel. The [statement guide](T3.5R/audit/correspondence.md) covers twelve numbered results and the final remark, with [five additional proofs](T3.5R/audit/paper-replay.log) checked separately. The [Taylor certificates](T3.5R/audit/base-paths.log) cover 15,337 integration steps.

T3.5R 的 516 个项目模块及另列的 5 份补充证明已编译并通过 Lean 内核重放。论文的 12 个编号结果和注记 9.3 均有[逐项说明](T3.5R/audit/verification-zh.md)。命题 8.2 已给出机械坐标下的双向分类。第 9 节增加了离散采样和第一模态重构误差的严格界。

## T2 · A sharp bound on limit cycles of odd septic Liénard systems

Kun Feng  
Beijing University of Chemical Technology  
kunfengphd@gmail.com

## Version 2.5 · 13 December 2026

The author, Kun Feng, supplied the engineering context and posed the questions in Section 7. All numerical data in the examples are simulated.

第 7 节的工程背景由作者冯坤提供，研究问题由作者提出。算例数据全部来自仿真。

The [preprint](main.tex) studies classical Liénard systems with linear restoring force and an odd septic primitive of the damping term. The analytic argument gives at most three limit cycles counted with multiplicity, and at most two when the normalized linear coefficient is nonnegative. Both bounds are sharp for every prescribed positive damping strength.

The paper uses a maximal ordinate to select a positive section crossing in Section 2. Section 4 gives the principal comparison. Section 7 adds three [numerical examples](examples/README.md) for a single rotor mode, covering coexisting vibration amplitudes, a speed-dependent fold and the interpretation of changes in modal damping after a hypothetical bearing treatment. The examples use synthetic parameters, with no machine measurements or operational thresholds.

本文在第 2 节以最大绝对纵坐标选取正截面交点，第 4 节给出关键比较。第 7 节增加三个单模态转子算例，讨论振幅共存、转速相关的极限环折叠和假设轴承表面处理后的模态阻尼变化。转速为 6000 至 8000 rpm，位移取单边正峰值。算例采用设定参数，未使用设备实测数据，结果不能用作设备报警阈值或表面自修复的证据。

## Version 2.5 and verification · 版本与验证

[English LaTeX](main.tex) · [中英左右对照 LaTeX](bilingual/main.tex) · [Lean 4](lean/README.md) · [Axiom report](lean/axioms.txt) · [Programs and data](examples/README.md)

**Theorem 1 is formalized in Lean 4.** [Septic.main_theorem](lean/Attainment.lean) proves both bounds with multiplicities and their attainment by simple cycles at every prescribed positive damping strength. [FirstReturn.lean](lean/FirstReturn.lean) identifies the return used in the count with the physical first return to the positive vertical axis. Section 5 includes the corrected-energy construction used for sharpness in Lean.

**定理 1 已在 Lean 4 中完成形式化证明。** 该证明包含按重数计数的三环上界、线性系数非负时的二环上界，并证明任意给定正阻尼强度下都能选取相应系数使上界由简单极限环达到。第 5 节补充了形式化证明采用的修正能量构造。

The verification does not cover all of Theorem 6 at positive base height, the quadratic fit, the strong-damping calculation or the numerical experiments.

形式化验证尚未覆盖定理 6 在任意正基高处的完整结论、二次拟合、强阻尼计算及数值实验。

## Author contributions · 作者贡献

Kun Feng formulated the mathematical question from self-excited vibration in rotating machinery. He identified this limit-cycle problem as a special case of the second part of Hilbert's sixteenth problem, set the research direction, proposed approaches to the proof and guided the use of AI tools. The manuscript details the contributions and use of AI tools.

冯坤从旋转机械自激振动的工程问题中提炼出数学问题，确认其属于 Hilbert 第十六问题第二部分的特例，确定研究方向，提出证明思路并指导 AI 工具的使用。论文文末列出作者贡献和 AI 工具使用说明。

## Building the manuscript

Run pdfLaTeX three times from this directory to resolve the labels and citations.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

For the parallel Chinese–English edition, compile `bilingual/main.tex` with XeLaTeX or Tectonic. The figure and bibliography are embedded. The proof, code and examples are supplied for independent scrutiny. This is a preprint.
