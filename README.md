# A sharp bound on limit cycles of odd septic Liénard systems

Kun Feng  
Beijing University of Chemical Technology  
kunfengphd@gmail.com

## Version 2 · 13 December 2026

The author, Kun Feng, supplied the engineering context and posed the questions in Section 7. All numerical data in the examples are simulated.

第 7 节的工程背景由作者冯坤提供，研究问题由作者提出。算例数据全部来自仿真。

The [preprint](main.tex) studies classical Liénard systems with linear restoring force and an odd septic primitive of the damping term. The analytic argument gives at most three limit cycles counted with multiplicity, and at most two when the normalized linear coefficient is nonnegative. Both bounds are sharp for every prescribed positive damping strength.

Version 2 uses a maximal ordinate to select a positive section crossing in Section 2. Section 4 gives the principal comparison. Section 7 adds three [numerical examples](examples/README.md) for a single rotor mode, covering coexisting vibration amplitudes, a speed-dependent fold and the interpretation of changes in modal damping after a hypothetical bearing treatment. The examples use synthetic parameters, with no machine measurements or operational thresholds.

第 2 版在第 2 节以最大绝对纵坐标选取正截面交点，第 4 节给出关键比较。第 7 节增加三个单模态转子算例，讨论振幅共存、转速相关的极限环折叠和假设轴承表面处理后的模态阻尼变化。转速为 6000 至 8000 rpm，位移取单边正峰值。算例采用设定参数，未使用设备实测数据，结果不能用作设备报警阈值或表面自修复的证据。

## Verification · 形式化验证

[Lean code and bilingual scope statement](lean/README.md) · [Axiom report](lean/axioms.txt)

The Lean 4 formalization is partial. The return-map correspondence and upper bound have explicit hypotheses. The main theorem has not been verified in full. The paper describes the use of AI tools.

Lean 4 代码完成了部分证明。返回映射对应关系和上界定理仍含明确的假设，主定理尚未完成全部形式化验证。论文附有 AI 工具使用说明。

## Building the manuscript

Run pdfLaTeX three times from this directory to resolve the labels and citations.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The figure and bibliography are embedded. The proof, code and examples are supplied for independent scrutiny. This is a preprint.
