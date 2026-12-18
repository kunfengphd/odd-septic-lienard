import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Septic.Budget

theorem envelope (s t : ℝ) (hs : 0.075 ≤ s) (ht : 0.157 ≤ t) :
    2 * Real.exp (-s) / (3.5*(1-Real.exp (-t))) < 3.7 := by
  have he : 1.0778 ≤ Real.exp s := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := s) (by linarith), sq_nonneg (s-0.075)]
  have hf : 1.1693 ≤ Real.exp t := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := t) (by linarith), sq_nonneg (t-0.157)]
  have ha : Real.exp (-s) < 0.928 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos s)]
    linarith
  have hb : Real.exp (-t) < 0.856 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos t)]
    linarith
  apply (div_lt_iff₀ (by linarith : 0 < 3.5*(1-Real.exp (-t)))).2
  linarith

theorem transient (w u : ℝ) (hw : |w| ≤ 0.12 + 3.7 * (3*0.015 + 0.0025))
    (hu : |u| ≤ 0.0025) : |0.015*w + u| ≤ 0.00693625 ∧ (0.00693625:ℝ) < 0.007 := by
  rw [abs_le] at hw hu
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · norm_num

theorem ambiguous_damping (v g : ℝ) (hv : |v| < 3) :
    -(g + 0.015*0.05)*v = -(g + 0.015*0.07)*v + 0.0003*v ∧
    |0.0003*v| < 0.0025 ∧ (0.05:ℝ) + 0.01 < 0.07 := by
  rw [abs_lt] at hv
  rw [abs_lt]
  refine ⟨by ring, ⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem times (π₀ : ℝ) (hp : 3.14 < π₀) :
    (4.4:ℝ)/0.13 + 2*0.13/0.08 < 38 ∧
    41*38/(100*π₀) < 5 ∧ 38/(100*π₀) < 0.15 ∧
    (0.45:ℝ)^2 + 2*0.007*0.95 < 0.5^2 := by
  have h : 0 < 100*π₀ := by linarith
  rw [div_lt_iff₀ h, div_lt_iff₀ h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Septic.Budget
