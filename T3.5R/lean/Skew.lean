import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Rotor.Skew

theorem primitive_positive (a b c x : ℝ) (hb : a^2/4 < b)
    (hc : 0 < c) (hx : x ≠ 0) :
    0 < x * (x^7+a*x^5+b*x^3+c*x) := by
  have z : 0 < b - a^2/4 := by linarith
  rw [show x * (x^7+a*x^5+b*x^3+c*x) =
    x^2 * (x^2 * ((x^2+a/2)^2 + (b-a^2/4)) + c) by ring]
  positivity

/-- The shifted-coordinate energy is 2k W, k = lambda squared.
The skew coupling cancels exactly for any constant gamma. -/
theorem decay_identity (x y w z : ℝ → ℝ) (t k γ d A : ℝ)
    (hx : HasDerivAt x (y t - A + γ*w t) t)
    (hy : HasDerivAt y (-x t) t)
    (hw : HasDerivAt w (z t - d*w t - γ*x t) t)
    (hz : HasDerivAt z (-k*w t) t) :
    HasDerivAt (fun r => k*(x r*x r + y r*y r + w r*w r) + z r*z r)
      (-2*k*(x t*A+d*w t^2)) t := by
  have hd := ((((hx.mul hx).add (hy.mul hy)).add (hw.mul hw)).const_mul k).add (hz.mul hz)
  convert hd using 1 <;> first | rfl | ring

theorem strict_decay (x w k d A : ℝ) (hk : 0 < k) (hd : 0 < d)
    (ha : x ≠ 0 → 0 < x*A) (hne : x ≠ 0 ∨ w ≠ 0) :
    -2*k*(x*A + d*w^2) < 0 := by
  have pos : 0 < x*A + d*w^2 := by
    by_cases hx : x = 0
    · have hw := hne.resolve_left (not_not.mpr hx)
      rw [hx, zero_mul, zero_add]
      positivity
    · exact add_pos_of_pos_of_nonneg (ha hx) (by positivity)
  exact mul_neg_of_neg_of_pos (by linarith) pos

end Rotor.Skew
