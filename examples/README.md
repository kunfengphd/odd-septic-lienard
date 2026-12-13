# Septic oscillator numerical checks

The author, Kun Feng, supplied the engineering context and posed the questions in Section 7. All cases are dimensionless simulations with illustrative parameters. No machine measurements were used.

第 7 节的工程背景由作者冯坤提供，研究问题由作者提出。算例使用设定参数，数据为仿真结果，未使用设备实测数据。

## Run

Use Python 3.12 and the packages in `requirements.txt`. From this directory run

```sh
python -m pip install -r requirements.txt
python verify.py
```

The script overwrites its five CSV files and `verification.json` beside the script. The worksheet to read first is `summary.csv`. Columns ending in `_um` give displacement in micrometres. Peak is the maximum positive displacement from the zero position. Time in milliseconds is obtained from the modal frequency of 50 Hz in every row.

## Model and input scenarios

Write the time variable as τ = 2π(50 Hz)t, with t in seconds. The equation is

    x'' + ε F'(x)x' + x = 0
    F(x) = x⁷ + a x⁵ + b x³ + c x
    ε = 0.015,   a = −6.890625,   1 displacement unit = 20 µm.

The speed N in rpm indexes the operating case. Only the second design assigns a dependence of c on speed. The examples hold the other model parameters fixed within each design.

* **Design 1 at 7000 rpm.** Fitting the averaged damping G(z) = c + 3bz/4 + 5az²/8 + 35z³/64 at z = (15/20)², (30/20)², (45/20)² gives b₀ = 11.304931640625 and c₀ = −3.5039520263671875. Here z is squared dimensionless peak displacement. For this b₀ the polynomial is exactly G(z) = (35/64)z(z−3.9375)² + c. At c = 0 the averaged low branch reaches the origin when the other two averaged roots coalesce.
* **Design 2.** Set b = b₀ + 0.35. Let c* make the upper stationary point of G a double root, giving c* ≈ −1.0254653851. Use c(N) = c* − (N − 7000)/10000 at 6000, 7000 and 8000 rpm. Raising b separates the upper fold from c = 0. At 7000 rpm the averaged upper root is double, while the numerical fold occurs near 7017.55 rpm. The double root is recorded in `folds.csv`.
* **Design 3 at 8000 rpm.** Set b = b₀ − 0.35. Compare c = −0.05 and +0.05. For positive c the origin is linearly attracting and coexists with an attracting outer cycle and a repelling intermediate cycle. The equilibrium is excluded from the list of positive peaks.

## Numerical method

Start at (x,v) = (r,0) with v = dx/dτ and r > 0. Integrate with DOP853. A positive peak occurs at a downward crossing of v = 0, since v' = −x there. The second such event, including the initial one, gives P(r) and Tτ. Scan the displacement D(r,c) = P(r,c) − r over 0.025 ≤ r ≤ 2.4 in increments of 0.025. Brent refinement of sign changes determines the reported cycles. The averaged roots serve only for a comparison after the numerical brackets have been found.

Integrate L = −ε ∫ F'(x(τ)) dτ over one return. Off a fixed point the map derivative is (r/P(r)) exp(L), accounting for the velocities normal to the section. At a periodic orbit the transverse Floquet multiplier is μ = exp(L). Values below one indicate attraction, and values above one indicate repulsion. As an independent derivative check, integrate the linearized system with initial tangent (1,0). At the event v = 0 the time-of-event correction to the x component vanishes. That component is the column J in `cycles.csv`.

The coarse pass uses relative and absolute tolerances 3×10⁻¹¹ and 3×10⁻¹³, with maximum step 0.25. The refined pass uses 4×10⁻¹⁴ and 4×10⁻¹⁶, with maximum step 0.10. A separate check integrates x' = Y − ε F(x), Y' = −x, starting at Y = ε F(r), using tolerances 1.2×10⁻¹³ and 1.2×10⁻¹⁵ with maximum step 0.055. Reported discrepancies compare numerical calculations. A rigorous error bound would require an additional argument.

For each upper fold solve D = 0 and L = 0 simultaneously for (r,c), starting at the averaged fold, and set z = r². Check D_c and D_rr by centered differences at steps 0.0004 and 0.0002. Nonzero values provide numerical evidence of a nondegenerate fold. In design 2 the curve is sampled by fixing r and solving for c. The sign-change scan cannot establish completeness, particularly near tangencies, near the origin or outside the sampled range.

## Files

| File | Contents |
|---|---|
| `summary.csv` | Peaks, periods, nontrivial Floquet multipliers and stability by operating case |
| `cycles.csv` | Dimensionless roots, averaged amplitudes, solver brackets, convergence and coordinate checks |
| `return_maps.csv` | Sampled positive-peak maps in all six operating cases |
| `folds.csv` | Averaged and numerical upper folds, sensitivity estimates and residuals |
| `fold_curve.csv` | Local curve of periodic orbits through the design 2 fold in (c,z) and (N,peak) coordinates |
| `verification.json` | Input scales, software versions and maximum absolute discrepancies |

The script retains floating-point digits for reproducibility. Scales reported in these calculations do not imply instrument precision.


## Independent check

Run `python polar_check.py` to integrate the reported trajectories in polar coordinates with 8192 classical fourth-order Runge--Kutta steps per turn. The first line gives the number of trajectories and the maximum absolute differences in dimensionless return displacement, period in milliseconds and multiplier. The second line checks the high-amplitude fold of Example 2 with rounded inputs. This calculation is a consistency test and supplies no rigorous error enclosure.

The continuation file includes points beyond 8000 rpm to bracket both ends of the plotted branches. Figure 1(b) restricts the curve to the requested operating range.
