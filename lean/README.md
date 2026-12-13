# Lean 4 verification · Lean 4 形式化验证

**Partial formalization. The main theorem is not fully verified.** The current code proves a correspondence for the actual polynomial system conditional on a regular endpoint chart. It proves the count under further comparison hypotheses.

**部分形式化，主定理尚未完整验证。** 对原多项式系统，代码在正则端点参数化假设下证明周期轨道与返回位移零点的一一对应。在附加比较估计下，代码给出计数上界。

## Reproduction · 复现

Use Lean `v4.34.0-rc2` and mathlib commit `44ac711a0bebe1a2ea9d4ffa84264fd9134ed4d7`. The project pins both. From this directory run the following commands with elan and Git installed.

本目录固定了 Lean 和 mathlib 的版本。安装 elan 和 Git 后，在本目录运行下面的命令。

```sh
lake update
lake exe cache get
lake build
lake env lean -j1 Septic.lean
```

For a serial replay after obtaining the dependencies, use `lake env python replay.py`. The script uses a temporary directory and Python's standard library. The supplied [axiom report](axioms.txt) records a serial replay against the pinned local mathlib. No external solvers are needed.

也可以在取得依赖后运行 `lake env python replay.py`，逐文件串行编译。该脚本只用 Python 标准库，在临时目录内构建。[公理报告](axioms.txt) 来自本地固定版本的 mathlib。无需外部求解器。

## Scope · 核查范围

| File | English | 中文 |
|---|---|---|
| [Physical](Physical.lean) | Graph over the ordinate, unique nondegenerate peak and two interior level hits for a given right arc. | 给定右半轨后，按纵坐标换元，证明唯一非退化峰及各中间高度的两侧唯一横截。 |
| [Uniqueness](Uniqueness.lean) | Local initial-value existence, uniqueness, and agreement of intersecting global solution images. | 局部初值解存在与唯一性，以及相交的全域解轨迹重合。 |
| [Inverse](Inverse.lean) | Smooth local branches, first variation and endpoint laws for a jointly regular family. | 在给定联合正则解族下建立局部反支、一阶变分及端点微分关系。 |
| [Pairing](Pairing.lean) | Equal-value comparison and signed integrals with order and integrability hypotheses. | 等值比较及给定单调性、可积性下的配对积分符号。 |
| [Crossing](Crossing.lean) and [Closing](Closing.lean) | An extremal ordinate selects a section hit under an ordered half-map. A matched right arc extends to a periodic solution with exactly the prescribed axis hits. | 在有序半返回映射下，由最大绝对纵坐标选取截面代表。匹配右半轨经反对称延拓得到周期解，并确定全部过轴时刻。 |
| [Return](Return.lean) and [HalfMap](HalfMap.lean) | Regularity of the half-map and successive vanishing tests for the full, half and squared endpoint displacements through derivative three. | 构造正则半返回映射，证明全返回、半返回、端点平方位移从函数值至三阶导数的逐级消失条件等价。 |
| [T2](T2.lean) | Schwarzian identities, weighted comparison, integral estimates and Rolle counting with explicit analytic inputs. | 由明列的分析条件推出 Schwarzian 恒等式、加权比较、积分估计及计重 Rolle 论证。 |
| [Assemble](Assemble.lean) and [OrbitBound](OrbitBound.lean) | Transfer of every ordered four-root selection, including repetitions, to the eligible peak interval. | 将任一计重四零点选取转移到满足条件的峰高区间。 |
| [Correspondence](Correspondence.lean) | Bijection, local orders and a conditional cardinality bound for distinct geometric orbits. | 一一对应、局部重数与不同几何轨道数的条件上界。 |
| [Septic](Septic.lean) | Audit of 181 named theorems and the construction `ArcData.toInputs`. | 核查 181 项具名定理及构造 `ArcData.toInputs` 的公理依赖。 |

## Statements to inspect · 建议核查的命题

* `Septic.Physical.Chart.bijection` and `Chart.order` require `Chart`. This structure includes an open interval, two positive regular endpoint functions with positive derivatives, and coverage of **all** right arcs between consecutive axis hits. The section is the positive ordinate on the axis. The proof does not assume a bound on the number of orbits.
* `Septic.Physical.Chart.count` excludes a list of four roots counting repetitions of the full return displacement. A quadruple hit requires the first three derivatives to vanish, so the test also rules out flatter roots under the same hypotheses. `Chart.distinct` bounds the extended cardinality of the set of periodic orbit images by three. Both require `Estimates` as well as `Chart`.
* `Chart.bijection` 和 `Chart.order` 依赖 `Chart`，即开区间上的两个正则端点函数，函数值和导数均为正，且覆盖所有连续两次过轴之间的右半轨。截面为正纵半轴。此处未假设周期轨道数上界。
* `Chart.count` 排除全返回位移中按重数选出的四个零点。一个零点若重复计四次，则其一至三阶导数须同时为零，故这一检验也排除了更高重数及平坦零点。`Chart.distinct` 用扩展基数证明周期轨迹集合至多含三个元素。两者均额外依赖 `Estimates`。

## Remaining obligations · 尚待证明

1. Construct the complete chart from the ODE. Local existence and inverse branches do not by themselves yield smooth dependence of the whole peak family, its open interval, or the transverse extension at height zero.
2. For the actual arc family prove the sign cases, eligibility and cutoff, peak estimates, integrability, transport and splitting identities. In particular inspect `Estimates.arcs` and the fields `hTransport`, `hZ`, `hSplit`, `endU` and `prodB` of `Septic.ArcData`.
3. Complete the sharper two-cycle case, attainment at every prescribed strength, and the separate fitting and strong-damping arguments. The numerical examples are outside the Lean proof.

1. 从方程建立完整参数化，处理峰高参数族的光滑依赖、横截峰高集合为开区间以及基高零处的横截延拓。
2. 对实际半轨证明各符号分支、适用区间及截断条件、峰顶估计、可积性、输运与积分分解。尤其需要实例化 `Estimates.arcs` 中的 `Septic.ArcData`，包括上列各字段。
3. 完成二环改进、任意给定阻尼强度下的可达性，以及独立的拟合和强阻尼论证。数值算例不在 Lean 证明范围内。

All 182 dependency queries reported only `propext`, `Classical.choice` and `Quot.sound`. This audit checks proof dependencies. It cannot establish that the analytic hypotheses hold for every choice of the polynomial.

182 项依赖查询都只列出上述三项标准公理。公理核查只说明已写入的证明依赖哪些公理，不能替代对全部多项式参数验证分析假设。
