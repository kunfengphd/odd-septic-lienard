# Lean 4 proof of Theorem 1 · 定理 1 的 Lean 4 证明

**[Attainment.lean](Attainment.lean) · `Septic.main_theorem`** is the main statement. [Septic.lean](Septic.lean) imports the proof and the supporting results, including the physical first-return theorem. The proof starts with the polynomial vector field. Its only restriction on the damping strength is $\varepsilon>0$.

**[Attainment.lean](Attainment.lean) 中的 `Septic.main_theorem`** 是主定理。[Septic.lean](Septic.lean) 汇集主证明和有关物理首次返回的结果。证明从多项式向量场出发，对阻尼强度只要求 $\varepsilon>0$。

$$
\dot x=y-\varepsilon F(x),\qquad \dot y=-x,\qquad
F(x)=x^7+a x^5+b x^3+c x,\qquad a,b,c\in\mathbb R.
$$

## The three conclusions · 三项结论

| Statement | 数学结论 | Lean |
| --- | --- | --- |
| The total multiplicity of the periodic orbits is at most three. | 周期轨道按重数计至多三个。 | [`Septic.upper_three`](MainBound.lean) |
| If $c\ge 0$, the total multiplicity is at most two. | 当 $c\ge 0$ 时，按重数计至多两个。 | [`Septic.upper_two`](MainBound.lean) |
| At each prescribed $\varepsilon>0$, suitable coefficients give three simple cycles with $c<0$, or two simple cycles with $c>0$. | 对每个指定的 $\varepsilon>0$，可分别选取系数，使 $c<0$ 时恰有三个简单极限环，$c>0$ 时恰有两个。 | [`Septic.attain_three`, `Septic.attain_two`](Attainment.lean) |

The quantifiers in the last row allow the coefficients to depend on $\varepsilon$. The result concerns the displayed odd septic family with linear restoring force.

最后一项允许系数随指定的 $\varepsilon$ 改变。结论适用于上式给出的线性恢复力、奇七次多项式族。

## Reproducing the proof · 复现证明

[lean-toolchain](lean-toolchain) pins Lean to `leanprover/lean4:v4.34.0-rc2`. [lakefile.toml](lakefile.toml) pins mathlib to `44ac711a0bebe1a2ea9d4ffa84264fd9134ed4d7`. With elan, Git and Python 3 installed, run the following commands from the repository root.

Lean 与 mathlib 的版本分别由上述两个文件固定。安装 elan、Git 和 Python 3 后，从仓库根目录运行以下命令。

```sh
cd lean
lake update
lake exe cache get
lake env python replay.py
```

[replay.py](replay.py) compiles the sources in dependency order in a temporary directory. For a Lake build and the aggregate dependency report, run the following commands from `lean` after fetching the dependencies.

[replay.py](replay.py) 在临时目录内按依赖顺序编译源文件。取得依赖后，也可在 `lean` 内用 Lake 构建并查看汇总的公理依赖报告。

```sh
lake build
lake env lean -j1 Septic.lean
```

The output of `#print axioms Septic.main_theorem` lists `propext`, `Classical.choice` and `Quot.sound`. These are standard Lean axioms. The mathematical interpretation depends on the definitions below, in particular the return domain and the multiplicity convention.

`#print axioms Septic.main_theorem` 列出 Lean 的三个标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。理解形式化命题时，宜先核对下列定义，尤其是返回域和重数的含义。

The 48 Lean files were rebuilt in dependency order in a clean directory. The [dependency report](axioms.txt) covers 568 declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur. The report includes auxiliary constructions.

48 个 Lean 文件在空目录中按依赖顺序重新编译。[依赖报告](axioms.txt) 核查了 568 项声明，包含辅助构造，所列公理仅有上述三项。

## What is counted · 计数对象

**Trajectories.** [Physical.lean](Physical.lean) defines `Septic.Physical.SolvesAt` by the two differential equations in physical time. In [Crossing.lean](Crossing.lean), `Orbit` is the image of a nonconstant periodic solution. A shift of the time origin or a multiple of a period leaves this image unchanged. The finite bound on all such images implies isolation among periodic orbits.

**轨道。** [Physical.lean](Physical.lean) 用物理时间下的两个微分方程定义 `Septic.Physical.SolvesAt`。[Crossing.lean](Crossing.lean) 将 `Orbit` 定义为非常值周期解的轨道像。平移时间原点或采用周期的整数倍，得到的仍是同一条轨道。全部这类轨道像的数目有限，因而每条周期轨道都是孤立的。

**First return.** [OrbitZero.lean](OrbitZero.lean) defines `starts`, `nextHit` and `returnDomain`. The half-map $N$ takes the positive initial ordinate to the absolute value of the next negative ordinate. The full domain consists of those $s$ for which both $s$ and $N(s)$ belong to `starts`. On this open set the displacement is

**首次返回。** [OrbitZero.lean](OrbitZero.lean) 定义 `starts`、`nextHit` 和 `returnDomain`。半返回映射 $N$ 将正的初始纵坐标映到下一次过轴时负纵坐标的绝对值。全返回域要求 $s$ 与 $N(s)$ 均属于 `starts`。在这个开集上，返回位移为

$$
\Delta(s)=N(N(s))-s.
$$

[FirstReturn.lean](FirstReturn.lean) proves `returnDomain_open`, `return_path` and `first_return_iff`. The solution is $C^1$ across the join. It passes first through $x>0$, crosses the negative vertical axis once, then passes through $x<0$. Its first subsequent positive-axis hit is $(0,N(N(s)))$. Conversely, every physical first return has this form. `FirstReturn.unique` proves uniqueness of both the elapsed time and the return ordinate. `first_return_germ` shows that any map defined by these physical returns gives the same displacement near each point of the domain, with the same vanishing orders.

[FirstReturn.lean](FirstReturn.lean) 证明了返回域的开性和物理首次返回的双向刻画。轨道先经过 $x>0$，在负纵轴处穿越一次，再经过 $x<0$，两段在交点处拼接为 $C^1$ 解。此后首次到达正纵轴的位置为 $(0,N(N(s)))$。反过来，任何物理首次返回都具有上述形式。`FirstReturn.unique` 证明返回时间和返回纵坐标的唯一性。`first_return_germ` 证明按实际返回定义的映射在域内每一点附近给出相同的位移，零点阶数也相同。

**Multiplicity.** [Multiplicity.lean](Multiplicity.lean) assigns a zero of $\Delta$ one mark and adds one for each successive vanishing derivative through order three, stopping at the first nonzero derivative. A fourth mark would include a flat zero. `BoundThree.finite_order` excludes every fourth mark. Thus `totalOrder`, the cardinality of the marked set, recovers the sum of the actual orders. [MainBound.lean](MainBound.lean) connects these orders to the peak-coordinate displacement in `Septic.root_order`.

**重数。** [Multiplicity.lean](Multiplicity.lean) 用 `weight` 给 $\Delta$ 的每个零点一个标记，再依次检查一、二、三阶导数。每连续消失一阶便增加一个标记，遇到首个非零导数时停止。若前三阶导数全为零，包括平坦零点，就会出现第四个标记。`BoundThree.finite_order` 排除了这种情形。因此标记集的基数 `totalOrder` 恰为实际零点重数之和。[MainBound.lean](MainBound.lean) 中的 `Septic.root_order` 将这些重数与峰高参数下的位移零点阶数联系起来。

## From the equation to the bounds · 从方程到上界

1. **Local flow and section.** [PicardTime.lean](PicardTime.lean), [FlowChain.lean](FlowChain.lean) and [FlowBundle.lean](FlowBundle.lean) construct the smooth local flow and propagate it along a realized excursion. [ShotDomain.lean](ShotDomain.lean) defines the admissible peak heights $t$. [Heights.lean](Heights.lean) proves that every higher peak is also admissible. [SectionOrder.lean](SectionOrder.lean), [Closing.lean](Closing.lean) and [OrbitZero.lean](OrbitZero.lean) identify periodic orbit images with return zeros.

   **局部流与截面。** 由局部流沿已实现的半轨延拓，得到对物理时间和峰高参数的联合光滑性。峰高的取值域由实际半轨定义。若某一峰高可实现，则更高的峰高也可实现。利用截面上的次序和中心对称性，可建立周期轨道像与返回位移零点的一一对应。

2. **The two endpoints.** In the right half-plane set $h=x^2/2$ and use the ordinate as the independent variable. [TimeGraph.lean](TimeGraph.lean) gives $u_y=\phi(u)-y$ with $\phi(h)=\varepsilon F(\sqrt{2h})$. [CrossTime.lean](CrossTime.lean) and [LevelBranch.lean](LevelBranch.lean) use the transverse coordinate $x$ at the axis. At the peak, [TwoSides.lean](TwoSides.lean) gives continuously meeting branches. [Joining.lean](Joining.lean) identifies their endpoint functions with the physical ones.

   **两个端点。** 右半平面内取 $h=x^2/2$，以纵坐标为自变量，得到 $u_y=\phi(u)-y$。纵轴附近先用横坐标 $x$ 建立光滑反函数，回到高度坐标时只需平方根在零点连续。峰顶两支连续汇合。`Moving.panels` 把这样得到的端点函数与物理轨道的端点联系起来。

3. **Integral comparison.** [Pairing.lean](Pairing.lean) and [LowProfile.lean](LowProfile.lean) pair points at equal profile values and establish the low-interval integral signs. [Inverse.lean](Inverse.lean), [Transport.lean](Transport.lean) and [BranchFlow.lean](BranchFlow.lean) derive the variations, the correction from the moving endpoints and the Schwarzian difference. Near the peak, integrability follows from monotonicity of the two ordinates and continuity of the first variation along them.

   **积分比较。** 对剖面函数取值相同的点配对，得到低段积分的符号。反函数及变分方程给出移动端点修正项和 Schwarzian 导数之差。峰顶附近先由两支纵坐标的单调性证明逆速度可积，再利用一阶变分沿各支的连续性处理其余积分。

4. **Counting.** [SignCases.lean](SignCases.lean) separates the possible sign patterns. [ArcLink.lean](ArcLink.lean) supplies the comparison estimates used by [T2.lean](T2.lean). In the three-change case the stationary-point estimate controls the logarithmic ratio. Repeated applications of Rolle's theorem account for repeated zeros. [PhysicalBound.lean](PhysicalBound.lean) and [MainBound.lean](MainBound.lean) discharge the hypotheses of the counting argument for the original system.

   **计数。** 按符号变化分类。在三次变号的情形，用驻点处的估计控制对数比函数，再利用计入重复零点的 Rolle 定理完成计数。[T2.lean](T2.lean) 中的 `bound_from_arc_data` 是条件性中间结论。[MainBound.lean](MainBound.lean) 中的 `Septic.upper_bounds` 已对原系统证明所需条件。

## Attaining both bounds · 两个上界的可达性

[WeakArc.lean](WeakArc.lean) controls $x^2+y^2$ along an entire excursion at weak damping. [Corrected.lean](Corrected.lean) constructs a polynomial correction to the energy. Its derivative determines the signs of the endpoint gap at selected peak heights for sufficiently small positive damping. [SharpTests.lean](SharpTests.lean) uses the intermediate value theorem on disjoint open intervals.

[WeakArc.lean](WeakArc.lean) 在弱阻尼下控制整段半轨的 $x^2+y^2$。[Corrected.lean](Corrected.lean) 构造能量的多项式修正项，根据修正能量的导数确定充分小正阻尼下各测试峰高处端点位移的符号。[SharpTests.lean](SharpTests.lean) 在互不相交的开区间内应用介值定理。

| $(a,b,c)$ | Peak heights $t$ · 测试峰高 | Signs of `testGap` · 位移符号 |
| --- | --- | --- |
| $(-21/4,385/48,-105/32)$ | $1/4,3/4,5/4,7/4$ | $-,+,-,+$ |
| $(-7/4,-35/48,35/32)$ | $1/4,3/4,5/4$ | $+,-,+$ |

[ScaleOrbit.lean](ScaleOrbit.lean) transports the examples from a weak strength $\delta$ to any prescribed $\varepsilon>0$ by choosing $q>0$ with $\varepsilon q^6=\delta$. The dilation $(x,y)\mapsto(qx,qy)$ changes the coefficients to $(q^2a,q^4b,q^6c)$. Once the geometric count reaches the multiplicity bound, an additional mark is impossible. This proves simplicity of every cycle in each example.

[ScaleOrbit.lean](ScaleOrbit.lean) 取满足 $\varepsilon q^6=\delta$ 的 $q>0$，将弱阻尼强度 $\delta$ 下的算例推广到任意给定的 $\varepsilon>0$。伸缩 $(x,y)\mapsto(qx,qy)$ 后，系数变为 $(q^2a,q^4b,q^6c)$。当不同轨道的条数已经达到重数上界时，任何重根都会多出至少一个标记。因此两组算例中的极限环都是简单的。

## Scope · 验证范围

The formal proof covers the three conclusions of Theorem 1 at the physical section $\ell=0$. Some intermediate lemmas allow a positive base height. The full statement of Theorem 6 for $\ell>0$, the quadratic-fitting analysis, the appendix on the limits of the Schwarzian comparison and the engineering simulations remain outside the scope of this proof. Lean checks the formal statements and their proofs. The discussion in the paper follows its own exposition.

形式化证明覆盖物理截面 $\ell=0$ 上定理 1 的三项结论。部分中间引理允许正基高。定理 6 在 $\ell>0$ 时的完整结论、二次拟合分析、讨论 Schwarzian 比较适用范围的附录及工程仿真均未整体验证。Lean 检查的是形式化命题及其证明，论文正文另按数学叙述展开。

AI tools assisted with the development of the Lean proofs and the preparation of this guide.

Lean 证明的编写和本说明的整理使用了 AI tools。
