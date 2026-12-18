import MScaleAlgebra

/-! Effective strength in the compact coordinates. The universal lower
bound is elementary and needs no compactness or choice of minimizer. -/
open Real
noncomputable section
namespace Rotor.Joint
open Drift

def M (a b : ℝ) := max |a| (√|b|)
def D₀ (p : ℝ) := max |Compact.a p| (√(p*|Compact.b p|))

variable {a b α p ε : ℝ}

theorem lower (p : ℝ) : 1/4 ≤ D₀ p := by
  by_cases ha : 1/4 ≤ |Compact.a p|
  · exact ha.trans (le_max_left _ _)
  have hx := abs_lt.mp (not_le.mp ha)
  unfold Compact.a at hx
  have hp : 5/21 < p := by linarith
  have hb : 25/48 < |Compact.b p| := by
    apply lt_of_lt_of_le _ (neg_le_abs _)
    unfold Compact.b
    linarith
  apply le_trans _ (le_max_right _ _)
  apply Real.le_sqrt_of_sq_le
  have h := mul_lt_mul_of_pos_left hb (by linarith : 0 < p)
  linarith

theorem size (hα : 0 < α) (hp : 0 < p) (ha : p*a/α = Compact.a p)
    (hb : p*b/α^2 = Compact.b p) : D₀ p = p/α*M a b := by
  have h₁ : |Compact.a p| = p/α*|a| := by
    rw [← ha,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hα]
    ring
  have h₂ : √(p*|Compact.b p|) = p/α*√|b| := by
    refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (by positivity))
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _),← hb,abs_div,abs_mul,abs_of_pos hp,
      abs_of_pos (sq_pos_of_pos hα)]
    ring
  rw [D₀,h₁,h₂,M,mul_max_of_nonneg _ _ (div_pos hp hα).le]

theorem effective (hα : 0 < α) (hp : 0 < p) (hq : p ≤ 1)
    (ha : p*a/α = Compact.a p) (hb : p*b/α^2 = Compact.b p) (hε : 0 < ε) :
    ε*α^3/p = ε*M a b^3*p^2/D₀ p^3 ∧ ε*α^3/p ≤ 64*ε*M a b^3 := by
  have he : ε*α^3/p = ε*M a b^3*p^2/D₀ p^3 := by
    have hd : 0 < D₀ p := lt_of_lt_of_le (by norm_num) (lower p)
    rw [eq_div_iff (pow_pos hd 3).ne',size hα hp ha hb]
    field_simp
  refine ⟨he,?_⟩
  rw [he]
  have hd := lower p
  have h₁ : (1:ℝ)/64 ≤ D₀ p^3 := by
    convert! pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hd 3 using 1
    norm_num
  have h₂ : p^2 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hq 2
  have h₃ : 0 ≤ ε*M a b^3 :=
    mul_nonneg hε.le (pow_nonneg ((abs_nonneg a).trans (le_max_left _ _)) _)
  rw [div_le_iff₀ (by linarith : 0 < D₀ p^3)]
  linarith only [mul_le_mul_of_nonneg_left (show p^2 ≤ 64*D₀ p^3 by linarith) h₃]

end Rotor.Joint
end
