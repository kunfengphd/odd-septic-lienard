import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Set
open scoped Topology
noncomputable section
namespace Septic.Boundary

/-- Write R(z)+a z² = z L(z). This hypothesis is weaker than the
strict convexity used to get a positive increasing quotient L in D5. -/
theorem flat (C L : ℝ → ℝ)
    (pos : ∀ x > 0, 0 < L x)
    (mono : MonotoneOn L (Ioi 0))
    (off : ∀ b, 0 ≤ b → C b = 0)
    (onDomain : ∀ b < 0, 0 < C b ∧ ∃ z > 0, C b < (-b - L z)*z) :
    HasDerivAt C 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  have he : ∀ᶠ b : ℝ in 𝓝[≠] 0, -L ε < b :=
    (lt_mem_nhds (show -L ε < (0:ℝ) by linarith [pos ε hε])).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with b hb
  simp only [Real.dist_eq, sub_zero, zero_add, smul_eq_mul, off 0 le_rfl]
  by_cases h : 0 ≤ b
  · simpa [off b h] using hε
  have hn := lt_of_not_ge h
  obtain ⟨hc,z,hz,hc'⟩ := onDomain b hn
  have hl : L z < -b := by
    by_contra! hle
    nlinarith
  have hez : z < ε := by
    by_contra! hze
    have h1 := mono (show ε ∈ Ioi 0 from hε) (show z ∈ Ioi 0 from hz) hze
    linarith
  rw [abs_mul, abs_inv, abs_of_neg hn, abs_of_pos hc, ← div_eq_inv_mul]
  apply (div_lt_iff₀ (neg_pos.mpr hn)).2
  nlinarith [mul_pos (pos z hz) hz]

theorem flat_quadratic (C L : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (lower : ∀ x > 0, a*x ≤ L x)
    (upper : ∀ b < 0, ∃ z > 0, C b < (-b - L z)*z)
    (b : ℝ) (hb : b < 0) :
    C b < b^2/(4*a) := by
  obtain ⟨z,hz,h⟩ := upper b hb
  have h1 : C b < (-b-a*z)*z := by nlinarith [lower z hz]
  apply (lt_div_iff₀ (by linarith : 0 < 4*a)).2
  nlinarith [mul_lt_mul_of_pos_right h1 ha, sq_nonneg (b+2*a*z)]

end Septic.Boundary
