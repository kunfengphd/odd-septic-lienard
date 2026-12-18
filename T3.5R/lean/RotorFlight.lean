import RotorCapture
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A bounded clock for a monotone flight. It does not require a partition into
slow and fast portions, and has a regular derivative even at zero speed. -/
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Rotor.Trap

theorem papers_boxes {a b c : ℝ} (ha : |a+6.890625| ≤ 0.01)
    (hb : |b-10.954931640625| ≤ 0.01 ∨ |b-12| ≤ 0.01)
    (hc : |c-0.05| ≤ 0.01) : Box a b c := by
  simp only [abs_le] at ha hb hc
  rcases hb with hb | hb <;> constructor <;> linarith

theorem displacement {x v : ℝ} (h : x^2 + v^2 < 0.24) :
    |20*x| < 9.8 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (x-0.49),sq_nonneg (x+0.49)]

def clock (x p : ℝ) : ℝ := 5*x + x*(0.9/(p+0.3))

theorem clock_bound {x p : ℝ} (hx : |x| ≤ 2.2) (hp : 0 ≤ p) :
    |clock x p| ≤ 17.6 := by
  have hb : |0.9/(p+0.3)| ≤ 3 := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 0.9/(p+0.3))]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold clock
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)]
  linarith [mul_le_mul hx hb (abs_nonneg _) (by norm_num)]

set_option maxHeartbeats 600000 in
theorem clock_poly {x p g u : ℝ} (hp : 0 ≤ p) (hg : |g| ≤ 2.6)
    (hu : |u| ≤ 0.007) (hr : 0.20 ≤ x^2 + p^2) :
    (p+0.3)^2 ≤ 5*p*(p+0.3)^2 + 0.9*(p*(p+0.3)+x*(x+g*p-u)) := by
  have hu' : |g*p-u| ≤ 2.6*p+0.007 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hp]
    exact add_le_add (mul_le_mul_of_nonneg_right hg hp) hu
  have hx : -(x*(g*p-u)) ≤ |x| * (2.6*p+0.007) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
  rcases le_total p 0.2 with hs | hs
  · have hb : |x| ≤ x^2+0.25 := by linarith [sq_nonneg (|x|-0.5),sq_abs x]
    have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2.6*p+0.007 by linarith)
    have hc := mul_nonneg (show 0 ≤ 1-(2.6*p+0.007) by linarith) (sub_nonneg.mpr hr)
    have hd := mul_nonneg (show 0 ≤ p+0.28 by linarith) (sq_nonneg (p-0.14))
    linarith only [hx,hl,hc,hd,sq_nonneg (p-0.125),sq_nonneg p,hp]
  · have hb := sq_nonneg (|x|-(2.6*p+0.007)/2)
    linarith only [hx,hb,sq_abs x,mul_le_mul_of_nonneg_right hs (sq_nonneg p),
      sq_nonneg (p-0.2),hs]

end Rotor.Trap
end


open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Rotor.Trap

theorem clock_ac {x p : ℝ → ℝ} {s t : ℝ}
    (hx : AbsolutelyContinuousOnInterval x s t)
    (hp : AbsolutelyContinuousOnInterval p s t)
    (hn : ∀ z ∈ [[s,t]], 0 ≤ p z) :
    AbsolutelyContinuousOnInterval (fun z => clock (x z) (p z)) s t := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hp.continuousOn
  have hm : MapsTo p [[s,t]] (Icc 0 C) := by
    intro z hz
    exact ⟨hn z hz, (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z hz)⟩
  have hc : ContDiffOn ℝ 1 (fun r : ℝ => 0.9/(r+0.3)) (Icc 0 C) := by
    apply contDiffOn_const.div (contDiffOn_id.add contDiffOn_const)
    intro r hr
    change r+0.3 ≠ 0
    linarith [hr.1]
  obtain ⟨_,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 C) isCompact_Icc
  exact (hx.const_mul 5).add (hx.mul (hL.comp_absolutelyContinuousOnInterval hm hp))

theorem clock_rate {x p : ℝ → ℝ} {z g u : ℝ}
    (hx : HasDerivAt x (p z) z) (hp : HasDerivAt p (-x z-g*p z+u) z)
    (hn : 0 ≤ p z) (hg : |g| ≤ 2.6) (hu : |u| ≤ 0.007)
    (hr : 0.20 ≤ x z^2 + p z^2) :
    0 ≤ deriv (fun i => clock (x i) (p i) - i) z := by
  have hpos : 0 < p z + 0.3 := by linarith
  have hd := (hasDerivAt_const z (0.9 : ℝ)).div (hp.add_const 0.3) hpos.ne'
  have h := ((hx.const_mul 5).add (hx.mul hd)).sub (hasDerivAt_id z)
  change 0 ≤ deriv _ z
  exact le_trans (by
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, id]
    field_simp
    linarith only [clock_poly hn hg hu hr]) h.deriv.symm.le

/-- Elapsed dimensionless time of any monotone interval before capture.
Use (x,p,u) on ascent, and (-x,-v,-u) on descent. -/
theorem flight {x p g u : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hx : AbsolutelyContinuousOnInterval x s t)
    (hp : AbsolutelyContinuousOnInterval p s t)
    (box : ∀ z ∈ Icc s t, |x z| ≤ 2.2 ∧ 0 ≤ p z ∧ 0.20 ≤ x z^2 + p z^2)
    (dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (p z) z ∧
      HasDerivAt p (-x z-g z*p z+u z) z ∧ |g z| ≤ 2.6 ∧ |u z| ≤ 0.007) :
    t-s ≤ 35.2 := by
  have hc := clock_ac hx hp (by rw [uIcc_of_le hst]; exact fun z hz => (box z hz).2.1)
  have hi : AbsolutelyContinuousOnInterval (fun z : ℝ => z) s t :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have he : 0 ≤ (clock (x t) (p t) - t) - (clock (x s) (p s) - s) := by
    have ider := (hc.sub hi).integral_deriv_eq_sub
    simp only [Pi.sub_apply] at ider
    rw [← ider]
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [dyn] with z hz hzt
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz hzt
    exact clock_rate h₁ h₂ (box z hzt).2.1 h₃ h₄ (box z hzt).2.2
  have hs := box s (left_mem_Icc.mpr hst)
  have ht := box t (right_mem_Icc.mpr hst)
  linarith [(abs_le.mp (clock_bound hs.1 hs.2.1)).1,
    (abs_le.mp (clock_bound ht.1 ht.2.1)).2]

end Rotor.Trap
end

