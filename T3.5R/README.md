# Limit cycles and folds in a class of odd polynomial Liénard systems

**Kun Feng** · Beijing University of Chemical Technology  
kunfengphd@gmail.com · T3.5R · 18 December 2026

[LaTeX manuscript](main.tex) · [Lean sources](lean/) · [Reference arcs](arc-check/arcs.csv) · [Proof inventory](audit/expansion-statements.txt) · [Checksums](SHA256SUMS)

After a bearing repair, can an impact still trigger sustained vibration at large amplitude? The mathematical analysis distinguishes a fold of limit cycles from the basin boundary that determines access to the outer cycle. For a class of odd polynomial Liénard systems it gives a sharp count at arbitrary positive damping strength, a global fold criterion, moment bounds and boundary asymptotics.

The rotor example uses a synthetic two-mode model at 8,000 rpm. With identical linear damping and a post-impact modal speed of 12 mm/s, two choices of nonlinear damping give window peaks of 42–44 μm and at most 10 μm. These predictions hold under the specified load and parameter bounds. They are not measurements or operational alarm thresholds.

## 论文与验证范围

本稿从旋转机械轴承修复后的振动风险出发，区分大幅振荡何时存在和哪些初始状态会触发振荡。数学结论针对满足文中三阶导数条件的奇多项式 Liénard 系统。受迫两模态算例给出规定参数与载荷条件下的预测，未使用真实设备试验数据。

本目录提供完整研究源码，包括 469 个 Lean 模块和两份审计用 Lean 文件。论文使用的主核查程序涉及其中 423 个模块。已形式化的范围见论文第 23 页和下表。两种矩界的严格比较及收敛、九次临界射线修正和完整释放阈值论证仍采用论文中的数学证明。全套源码不代表论文每一项结论均已形式化。

## Building the paper

The figures and bibliography are embedded in `main.tex`. Run this command three times in this directory.

```
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

## Formal statements

| Subject | Source | Declaration |
| --- | --- | --- |
| Global diagram | [DTheorem](lean/DTheorem.lean) | `Rotor.DGlobal.global_diagram` |
| Basins | [BasinTheorem](lean/BasinTheorem.lean) | `Rotor.DGlobal.physical_frontier` |
| Normalized moments | [D2Moments](lean/D2Moments.lean) | `Rotor.MGrad.appendix_D2` |
| Boundary regularity | [D3Global](lean/D3Global.lean) | `Rotor.WLead.appendix_D3` |
| Next coefficient | [D3Expansion](lean/D3Expansion.lean) | `Rotor.WLead.refined_D3` |
| Three analytic branches | [MMomentContinuation](lean/MMomentContinuation.lean) | `Rotor.WLead.analytic_three` |
| Weak septic saddle | [SepticSaddle](lean/SepticSaddle.lean) | `Rotor.Joint.theorem_seven` |
| 76 reference arcs, 15,337 steps and forced responses | [JoinAll](lean/JoinAll.lean) | `Rotor.Join.all_verified` |

The full project contains 469 Lean modules and two additional Lean audit files. The primary checks use the 423 modules in the dependency closure of the selected results. The other modules retain earlier arguments and independent checks. The exact statements in the source determine the scope of formal verification. The strict comparison and convergence of the two moment bounds, the degree-nine correction at the critical ray and the complete release argument are proved on paper. The degree-nine coefficient also has an independent rational arithmetic check.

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
```

The first Python command builds the selected analytical modules. The second replays the expansion modules using Lean's kernel. The third includes the packed integer certificates and the forced rotor theorem. These checks take substantial time and disk space. For a fresh run select the same empty build directory with `--build` for the three Python commands. The two additional audit sources are in [audit](audit/).

## Contributions

The author formulated the research questions from rotor dynamics, identified the connection with the second part of Hilbert's sixteenth problem, set the research direction and posed questions at successive stages. AI tools assisted with mathematical analysis, computations, formalization and manuscript preparation. The author takes responsibility for the content of the paper.
