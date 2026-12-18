import T2
import Mathlib.Tactic.Positivity

/-! T3. Algebraic lemmas used by the geometric and engineering arguments.
The analytic expansions and the verified-integer integrator are external. -/
namespace Septic.Fold
noncomputable section
open Set

def P (t : ℝ) : ℝ := 500*t^3 - 475*t^2 + 205*t - 41

theorem weak_shift {t : ℝ} (ht : t ≤ 0) : P t < 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ht
  unfold P
  nlinarith [sq_nonneg t]

theorem weak_det {p : ℝ} (hp : p ≤ 1) :
    (18/35 : ℝ) * (343/301989888 * (2050*p-3000)) / ((-7/8)^2)
      = (2050*p-3000)/1310720 ∧ (2050*p-3000)/1310720 < 0 := by
  constructor
  · ring
  · linarith

/-- Hessian determinant for a composite function of B^2/A.
y and w denote the first and second derivatives of the outer function. -/
theorem quintic_det (a b y w : ℝ) (ha : 0 < a) :
    (2*b^2/a^3*y + (b^2/a^2)^2*w) * (2/a*y + (2*b/a)^2*w)
      - (-2*b/a^2*y - 2*b^3/a^3*w)^2 = 2*b^4/a^5*y*w := by
  have : a ≠ 0 := ne_of_gt ha
  field_simp
  ring

theorem return_above {f : ℝ → ℝ} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (h₁ : f y < f x) (h₂ : f y < f z) :
    ¬ Monotone f ∧ ¬ Antitone f :=
  ⟨fun h => (not_le.mpr h₁) (h hxy.le), fun h => (not_le.mpr h₂) (h hyz.le)⟩

theorem barrier_margin {a b r : ℝ} (ha : 4800.1044 < a)
    (hb : b < 4800.0991) (hr : r ≤ 3) :
    b + 300*r/1000000 < a - 300*r/1000000 := by
  linarith

/-- Sufficient algebraic positivity in the second repair box. -/
theorem repair_positive {a b c x : ℝ} (ha : -6.900625 ≤ a) (ha' : a ≤ 0)
    (hb : 11.99 ≤ b) (hc : 0 < c) (hx : 0 < x) :
    0 < x^7 + a*x^5 + b*x^3 + c*x := by
  have h : 0 < b - a^2/4 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) ha']
  have h' : 0 < (x^2+a/2)^2 + (b - a^2/4) := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) h
  have h'' := add_pos (mul_pos (pow_pos hx 3) h') (mul_pos hc hx)
  linarith

end
end Septic.Fold
#print axioms Septic.Fold.weak_shift
#print axioms Septic.Fold.weak_det
#print axioms Septic.Fold.quintic_det
#print axioms Septic.Fold.return_above
#print axioms Septic.Fold.barrier_margin
#print axioms Septic.Fold.repair_positive
