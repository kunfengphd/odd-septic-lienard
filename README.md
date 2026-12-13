# A sharp bound on limit cycles of odd septic Liénard systems

Kun Feng  
Beijing University of Chemical Technology  
kunfengphd@gmail.com

## Preprint

This repository contains the LaTeX source of a research preprint dated 13 December 2026. It studies the classical Liénard system with linear restoring force and an odd polynomial primitive of degree seven. The main result gives a sharp upper bound of three limit cycles, counted with multiplicity, for every positive damping strength.

The proof compares two endpoint maps on a half-orbit. Section 4 contains the principal estimate. Section 6 describes the scope of the comparison in quadratic fitting coordinates. Appendix A gives a strong-damping example.

## Building the manuscript

Run the following commands in the repository root with a standard TeX Live installation.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The bibliography is included in the source. No external figures, network access or shell escape are required.

## Lean verification · 形式化验证

[Lean code and bilingual scope statement](lean/README.md) · [Axiom report](lean/axioms.txt)

The Lean 4 formalization is partial. The return-map correspondence and upper bound have explicit hypotheses. The main theorem has not been verified in full. The paper describes the use of AI tools.

Lean 4 代码完成了部分证明。返回映射对应关系和上界定理仍含明确的假设，主定理尚未完成全部形式化验证。论文附有 AI 工具使用说明。
