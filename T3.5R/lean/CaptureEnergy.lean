import RotorWindow
import Mathlib.Analysis.ODE.ExistUnique

/-! Finite-time energy estimates for the untruncated two-mode system.
The skew coupling cancels exactly, including for merely measurable loads. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s t T : ℝ}

theorem damp_lower (p : Box a b c) (q : ℝ) : -2.6 ≤ damp a b c q := by
  have hl : 0 ≤ (q^2-3)^2*(7*q^2+7.495) := by positivity
  unfold damp
  linarith only [hl,sq_nonneg q,p.hc,
    mul_le_mul_of_nonneg_right p.ha (show 0 ≤ q^4 by positivity),
    mul_le_mul_of_nonneg_right p.hb (sq_nonneg q)]

def fullE (x v w y : ℝ) := x^2 + v^2 + 12.25*w^2 + y^2 + 1

def fullRate (x v y a b c f g : ℝ) :=
  -2*damp a b c x*v^2 - 0.7*y^2 + 2*f*v + 2*g*y

theorem rate_bound (p : Box a b c) (x v w y f g : ℝ)
    (hf : |f| ≤ 0.0025) (hg : |g| ≤ 0.0025) :
    fullRate x v y a b c f g ≤ 7 * fullE x v w y := by
  have h1 := (sq_le_sq₀ (abs_nonneg f) (by norm_num : (0:ℝ) ≤ 0.0025)).mpr hf
  have h2 := (sq_le_sq₀ (abs_nonneg g) (by norm_num : (0:ℝ) ≤ 0.0025)).mpr hg
  rw [sq_abs] at h1 h2
  unfold fullRate fullE
  linarith only [sq_nonneg x, sq_nonneg w, sq_nonneg y, sq_nonneg v, h1, h2,
    sq_nonneg (f-v), sq_nonneg (g-y),
    mul_le_mul_of_nonneg_right (damp_lower p x) (sq_nonneg v)]

theorem fullE_deriv {f g : ℝ}
    (hx : HasDerivAt x (v s) s)
    (hv : HasDerivAt v (-x s-damp a b c (x s)*v s+(0.015*y s+f)) s)
    (hw : HasDerivAt w (y s) s)
    (hy : HasDerivAt y (-0.35*y s-12.25*w s+(-0.015*v s+g)) s) :
    HasDerivAt (fun z => fullE (x z) (v z) (w z) (y z)) (fullRate (x s) (v s) (y s) a b c f g) s := by
  have he := ((((hx.pow 2).add (hv.pow 2)).add ((hw.pow 2).const_mul 12.25)).add (hy.pow 2)).add_const (1 : ℝ)
  convert! he using 1
  simp only [fullRate, Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem System.full_bound (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 t) :
    fullE (x t) (v t) (w t) (y t) ≤
    Real.exp (7*t) * fullE (x 0) (v 0) (w 0) (y 0) := by
  let E i := fullE (x i) (v i) (w i) (y i)
  have he : AbsolutelyContinuousOnInterval E 0 t := by
    have he := (((h.acX.mul h.acX).add (h.acV.mul h.acV)).add
      ((h.acW.mul h.acW).const_mul 12.25)).add (h.acY.mul h.acY)
    have hc : AbsolutelyContinuousOnInterval (fun _ => (1:ℝ)) 0 t :=
      (contDiff_const.contDiffOn).absolutelyContinuousOnInterval
    apply (he.add hc).congr
    intro z _
    simp only [E,fullE,sq,Pi.add_apply,Pi.mul_apply]
  let F := fun i : ℝ => Real.exp (-(7*i))
  have hf : AbsolutelyContinuousOnInterval F 0 t :=
    (show ContDiff ℝ 1 F by unfold F; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hm : 0 ≤ (-(F*E)) t - (-(F*E)) 0 := by
    rw [← (hf.mul he).neg.integral_deriv_eq_sub]
    apply intervalIntegral.integral_nonneg_of_ae_restrict h.ord
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [h.dyn] with z hz hzr
    obtain ⟨hx,hv,hw,hy,h₁,h₂⟩ := hz hzr
    have hd : HasDerivAt E (fullRate (x z) (v z) (y z) a b c (f₁ z) (f₂ z)) z :=
      fullE_deriv hx hv hw hy
    have he' : HasDerivAt F (F z * (-7)) z := by
      simpa only [F,mul_one,Pi.neg_apply] using (((hasDerivAt_id' z).const_mul (7:ℝ)).neg).exp
    change 0 ≤ deriv (-(F*E)) z
    rw [((he'.mul hd).neg).deriv]
    have hle : fullRate (x z) (v z) (y z) a b c (f₁ z) (f₂ z) ≤ 7 * E z :=
      rate_bound p _ _ _ _ _ _ h₁ h₂
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ F z from (Real.exp_pos _).le)]
  simp only [Pi.neg_apply,Pi.mul_apply,F,mul_zero,neg_zero,Real.exp_zero,one_mul] at hm
  rw [Real.exp_neg, inv_mul_eq_div] at hm
  change E t ≤ Real.exp (7*t)*E 0
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos _)]
  linarith only [hm]

end Rotor.Trap
end
