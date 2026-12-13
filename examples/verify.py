"""Reproducible numerical checks of a dimensionless septic oscillator.

All inputs are illustrative. One unit of x represents 20 micrometres.
The independent variable is tau = 2*pi*50*t, with t in seconds.
The model uses displacement x and its derivative v with respect to tau.
"""
from pathlib import Path
import csv
import json
import math
import platform

import numpy as np
import scipy
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root

EPS = 0.015
UNIT_UM = 20.0
F0_HZ = 50.0
OMEGA0 = 2 * math.pi * F0_HZ
TARGETS = np.array([15.0, 30.0, 45.0])
LEAD = 35.0 / 64.0
_, a2, a1, c_base = LEAD * np.poly((TARGETS / UNIT_UM) ** 2)
A = float(a2 * 8 / 5)
B = float(a1 * 4 / 3)
C = float(c_base)
OUT = Path(__file__).resolve().parent


def averaged_fold(b):
    """Upper stationary point of G and the c that makes it a double root."""
    p, q = A * 5 / 8, 3 * b / 4
    z = (-p + math.sqrt(p * p - 3 * LEAD * q)) / (3 * LEAD)
    return z, -z * (q + z * (p + LEAD * z))


def averaged_amplitudes(b, c):
    roots = np.roots([LEAD, 5 * A / 8, 3 * b / 4, c])
    z_star, c_star = averaged_fold(b)
    # A numerical polynomial solver can split a double root into two tiny
    # real or imaginary perturbations. Record this pair in the fold table.
    double = abs(c - c_star) < 1e-12
    return sorted(math.sqrt(r.real) for r in roots if abs(r.imag) < 1e-9 and r.real > 0
                  and not (double and abs(r.real-z_star) < 1e-5))


def damping(x, b, c):
    s = x * x
    return EPS * (c + s * (3 * b + s * (5 * A + 7 * s)))


def return_map(r, b, c, tight=False, variational=False):
    """Start at (r,0). Stop at the next positive peak and integrate divergence."""
    def rhs(tau, state):
        x, v = state[:2]
        d = damping(x, b, c)
        f = [v, -x - d * v, -d]
        if variational:
            j, k = state[3:]
            dx = EPS * x * (6 * b + x*x * (20 * A + 42*x*x))
            f.extend((k, -(1 + dx * v) * j - d * k))
        return f

    def peak(tau, state):
        return state[1]
    peak.direction = -1
    peak.terminal = 2  # The first downward crossing is at tau = 0.

    initial = [r, 0.0, 0.0] + ([1.0, 0.0] if variational else [])
    sol = solve_ivp(rhs, (0.0, 40.0), initial, method="DOP853",
                    events=peak, rtol=4e-14 if tight else 3e-11,
                    atol=4e-16 if tight else 3e-13, max_step=0.10 if tight else 0.25)
    if not sol.success or len(sol.t_events[0]) != 2 or sol.t_events[0][0] != 0.0:
        raise RuntimeError(f"Failed peak event for r={r}, b={b}, c={c}")
    end = sol.y_events[0][1]
    if end[0] <= 0:
        raise RuntimeError("Detected event was not a positive peak")
    return float(end[0]), float(sol.t_events[0][1]), float(end[2]), (
        float(end[3]) if variational else None)


def fold_point(b, tight=False):
    z0, c0 = averaged_fold(b)
    def residual(w):
        r, c = w
        pr, _, log_mult, _ = return_map(r, b, c, tight)
        return [pr - r, log_mult]
    ans = root(residual, [math.sqrt(z0), c0], tol=1e-11)
    if np.max(np.abs(ans.fun)) > 1e-9 or ans.x[0] <= 0:
        raise RuntimeError(f"Fold solver failed: {ans.message}")
    return tuple(map(float, ans.x))


def cases():
    _, cb = averaged_fold(B + 0.35)
    return [
        ("1_design", 7000, B, C),
        *[(f"2_{rpm}", rpm, B + 0.35, cb - (rpm-7000)/10000)
          for rpm in (6000, 7000, 8000)],
        ("3_negative", 8000, B - 0.35, -0.05),
        ("3_positive", 8000, B - 0.35, 0.05),
    ]

def lienard_map(r, b, c):
    """Independent coordinates Y = v + eps F(x) for the verification pass."""
    def profile(x):
        s = x * x
        return EPS * x * (c + s * (b + s * (A + s)))

    def rhs(tau, state):
        x, y = state
        return y - profile(x), -x

    def peak(tau, state):
        return state[1] - profile(state[0])
    peak.direction = -1
    peak.terminal = 2
    sol = solve_ivp(rhs, (0, 40), (r, profile(r)), method="DOP853", events=peak,
                    rtol=1.2e-13, atol=1.2e-15, max_step=0.055)
    if not sol.success or len(sol.t_events[0]) != 2 or sol.t_events[0][0] != 0.0:
        raise RuntimeError("Liénard-coordinate return failed")
    return float(sol.y_events[0][1][0]), float(sol.t_events[0][1])


def displacement(r, b, c, tight=False):
    return return_map(r, b, c, tight)[0] - r


def fold_row(label, b):
    z_avg, c_avg = averaged_fold(b)
    r, c = fold_point(b, True)
    r0, c0 = fold_point(b, False)
    pr, period, log_mu, j = return_map(r, b, c, True, True)
    pp, tp = lienard_map(r, b, c)

    def slopes(h):
        # Independent partial derivatives of the peak displacement D(r,c).
        dc = (displacement(r, b, c+h, True) - displacement(r, b, c-h, True)) / (2*h)
        drr = (displacement(r+h, b, c, True) - 2*(pr-r)
               + displacement(r-h, b, c, True)) / h**2
        return dc, drr
    dc0, drr0 = slopes(0.0004)
    dc, drr = slopes(0.0002)
    if abs(dc) < 0.001 or abs(drr) < 0.01 or max(abs(pr-r), abs(j-1), abs(log_mu)) > 1e-8:
        raise RuntimeError("Fold residual or nondegeneracy check failed")
    return dict(design=label, b=b, z_avg=z_avg, c_avg=c_avg, z_fold=r*r, c_fold=c,
                r_fold=r, peak_um=UNIT_UM*r, T_tau=period, T_ms=1000*period/OMEGA0,
                rpm_fold=(7000+10000*(c_avg-c) if label == '2' else ''), delta_c=c-c_avg,
                multiplier=math.exp(log_mu), return_residual=pr-r, J_minus_1=j-1,
                log_multiplier=log_mu, D_c=dc, D_rr=drr,
                step_change_D_c=abs(dc-dc0), step_change_D_rr=abs(drr-drr0),
                tolerance_change_c=abs(c-c0), tolerance_change_r=abs(r-r0),
                lienard_residual=pp-r, lienard_delta_period=abs(tp-period))


def fold_curve(fold):
    """Trace c versus z through the upper tangency in the second design."""
    b, rf = fold["b"], fold["r_fold"]
    out = []
    for dr in np.linspace(-0.12, 0.12, 49):
        r = float(rf + dr)
        z = r*r
        c_avg = -z * (3*b/4 + z * (5*A/8 + LEAD*z))
        c = brentq(lambda cc: displacement(r, b, cc), c_avg-0.2, c_avg+0.2,
                   xtol=3e-12, rtol=1e-13)
        # Use the refined fold itself at the central sample.
        if abs(dr) < 1e-13:
            c = fold["c_fold"]
        pr, period, lm, j = return_map(r, b, c, True, True)
        out.append(dict(b=b, c=c, z=z, peak_um=UNIT_UM*r, c_avg_at_z=c_avg,
                        rpm=7000+10000*(fold["c_avg"]-c),
                        T_tau=period, multiplier=math.exp(lm),
                        stability=stability(math.exp(lm)), residual=pr-r,
                        derivative_check=abs(j-math.exp(lm)*r/pr)))
    return out


def stability(mu):
    if abs(mu-1.0) < 1e-7:
        return "near neutral"
    return "attracting" if mu < 1.0 else "repelling"


def sample_case(label, b, c):
    """Identify sign-changing brackets from the numerical map alone."""
    data, brackets = [], []
    prev = None
    for r in np.linspace(0.025, 2.4, 96):
        r = float(r)
        pr, period, log_div, _ = return_map(r, b, c)
        d = pr-r
        data.append(dict(case=label, b=b, c=c, r=r, peak_um=UNIT_UM*r,
                         next_peak_um=UNIT_UM*pr, D_um=UNIT_UM*d, T_tau=period,
                         map_slope=(r/pr)*math.exp(log_div)))
        if prev is not None and prev[1]*d < 0:
            brackets.append((prev[0], r))
        if d == 0.0:
            raise RuntimeError("Grid hit a root. Shift the grid before bracketing.")
        prev = (r, d)
    return data, brackets


def cycle_row(label, b, c, branch, bracket, r_avg):
    def refine(tight):
        return brentq(lambda rr: displacement(rr, b, c, tight), *bracket,
                      xtol=5e-14, rtol=2e-15)
    r0 = refine(False)
    r = refine(True)
    pr, period, lm, j = return_map(r, b, c, True, True)
    _, period0, lm0, _ = return_map(r0, b, c)
    pp, tp = lienard_map(r, b, c)
    mu = math.exp(lm)
    return dict(case=label, branch=branch, a=A, b=b, c=c, epsilon=EPS,
                r=r, z=r*r, peak_um=UNIT_UM*r, averaged_um=UNIT_UM*r_avg,
                delta_avg_um=UNIT_UM*(r-r_avg), T_tau=period, multiplier=mu,
                stability=stability(mu), return_residual=pr-r, J=j,
                J_vs_multiplier=abs(j-mu), return_slope_error=abs(j-mu*r/pr),
                tolerance_change_r=abs(r-r0), tolerance_change_period=abs(period-period0),
                tolerance_change_mu=abs(mu-math.exp(lm0)),
                lienard_residual=pp-r, lienard_delta_period=abs(tp-period),
                bracket_lo=bracket[0], bracket_hi=bracket[1])


def save_csv(name, rows):
    with (OUT / name).open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def maxima(rows, keys):
    return {key: max(abs(row[key]) for row in rows) for key in keys}


def main():
    cycles, maps, folds = [], [], []
    for label, b in (("1", B), ("2", B+0.35), ("3", B-0.35)):
        row = fold_row(label, b)
        folds.append(row)
        print(f"Design {label} upper fold: c={row['c_fold']:.12f}, z={row['z_fold']:.12f}", flush=True)
    save_csv("folds.csv", folds)
    for label, rpm, b, c in cases():
        data, brackets = sample_case(label, b, c)
        for sample in data:
            sample["rpm"] = rpm
        maps.extend(data)
        averaged = averaged_amplitudes(b, c)
        if len(brackets) != len(averaged):
            raise RuntimeError(f"Check map grid and averaging comparison for {label}")
        for i, (bracket, ref) in enumerate(zip(brackets, averaged), start=1):
            item = cycle_row(label, b, c, i, bracket, ref)
            item.update(rpm=rpm, T_ms=1000*item["T_tau"]/OMEGA0, frequency_Hz=OMEGA0/item["T_tau"])
            cycles.append(item)
            print(f"{label} / {i}: {item['peak_um']:.8f} um, "
                  f"T_tau={item['T_tau']:.10f}, mu={item['multiplier']:.9f}", flush=True)
    save_csv("cycles.csv", cycles)
    save_csv("return_maps.csv", maps)
    columns = ("case", "rpm", "branch", "b", "c", "peak_um", "T_ms", "multiplier", "stability")
    save_csv("summary.csv", [{key: row[key] for key in columns} for row in cycles])
    curve = fold_curve(folds[1])
    save_csv("fold_curve.csv", curve)
    errors = maxima(cycles, ("return_residual", "J_vs_multiplier", "return_slope_error",
                             "tolerance_change_r", "tolerance_change_period", "tolerance_change_mu",
                             "lienard_residual", "lienard_delta_period"))
    if max(errors.values()) > 2e-7:
        raise RuntimeError(f"Unexpected convergence discrepancy: {errors}")
    stats = {
        "inputs": {"a": A, "b_base": B, "c_base": C, "epsilon": EPS,
                   "unit_um": UNIT_UM, "f0_Hz": F0_HZ},
        "software": {"Python": platform.python_version(), "NumPy": np.__version__,
                     "SciPy": scipy.__version__},
        "scan": {"r_min": 0.025, "r_max": 2.4, "step": 0.025,
                 "positive_fixed_points": {name: sum(row["case"] == name for row in cycles)
                                           for name, _, _, _ in cases()}},
        "cycles_max_abs": errors,
        "folds_max_abs": maxima(folds, ("return_residual", "J_minus_1", "log_multiplier",
            "tolerance_change_c", "tolerance_change_r", "lienard_residual", "lienard_delta_period")),
        "curve_max_abs": maxima(curve, ("residual", "derivative_check")),
        "limits": "Illustrative simulations. Numerical discrepancies are not certified bounds. "
                  "The finite grid does not exclude missed, tangent or out-of-range roots."
    }
    (OUT / "verification.json").write_text(json.dumps(stats, indent=2, allow_nan=False) + "\n",
                                           encoding="utf-8")
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()

