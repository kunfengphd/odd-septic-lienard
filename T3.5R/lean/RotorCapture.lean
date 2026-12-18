import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! A pointwise trapping certificate, independent of the table of reference arcs.
The gain .205 is chosen to complete the square at y = .192. -/
noncomputable section
namespace Rotor.Trap

def damp (a b c x : ℝ) := 0.015 * (7*x^6 + 5*a*x^4 + 3*b*x^2 + c)
def energy (x v : ℝ) := x^2 + v^2 + 0.205*(x^2-0.16)*(x*v)
def rate (x v f u : ℝ) := -2*f*v^2 + 2*u*v +
  0.205*((3*x^2-0.16)*v^2 - (x^2-0.16)*x^2 + (x^2-0.16)*(x*u - f*(x*v)))

/-- A rectangle containing BOTH boxes of Theorem R. -/
structure Box (a b c : ℝ) : Prop where
  ha : -6.901 ≤ a
  ha' : a ≤ -6.88
  hb : 10.94 ≤ b
  hb' : b ≤ 12.01
  hc : 0.04 ≤ c
  hc' : c ≤ 0.06

theorem bounds {a b c x : ℝ} (h : Box a b c) (hx : x^2 ≤ 0.24) :
    0.49*x^2 - 0.52*(x^2)^2 ≤ damp a b c x ∧
    0 ≤ damp a b c x ∧ damp a b c x ≤ 0.55*x^2 + 0.001 := by
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h
  unfold damp
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ x^4 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hb (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ x^4 by positivity)
  have h4 := mul_le_mul_of_nonneg_right hb' (sq_nonneg x)
  have h5 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have h6 := mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)
  have h7 : 0 ≤ x^6 := by positivity
  have h8 : 0 ≤ x^4 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> linarith [sq_nonneg x]

theorem state_bounds {x v : ℝ} (h : x^2 + v^2 ≤ 0.24) :
    |x| ≤ 0.5 ∧ |x*v| ≤ 0.12 ∧ x^2 ≤ 0.24 := by
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [sq_nonneg (x-v), sq_nonneg (x+v), sq_nonneg (x-0.5), sq_nonneg (x+0.5)]

theorem band {x v : ℝ} (h : x^2 + v^2 ≤ 0.24) :
    |energy x v - (x^2 + v^2)| ≤ 0.004 := by
  obtain ⟨_, hv, hy⟩ := state_bounds h
  have ha : |x^2-0.16| ≤ 0.16 := abs_le.mpr ⟨by nlinarith, by linarith⟩
  unfold energy
  rw [add_sub_cancel_left, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<0.205), abs_mul]
  linarith [mul_le_mul ha hv (abs_nonneg _) (by norm_num)]

theorem cross_budget {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.24) :
    0.205 * |y-0.16| * (0.066*y+0.00362) ≤ 0.00033 := by
  rcases le_total y 0.16 with h | h
  · rw [abs_of_nonpos (by linarith : y - 0.16 ≤ 0)]
    nlinarith [sq_nonneg (y-0.053)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - 0.16)]
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]

theorem cross {x v f u : ℝ} (h : x^2 + v^2 ≤ 0.24) (hu : |u| ≤ 0.007)
    (hf : 0 ≤ f) (hf' : f ≤ 0.55*x^2 + 0.001) :
    0.205*(x^2-0.16)*(x*u-f*(x*v)) ≤ 0.00033 := by
  obtain ⟨hx,hv,hy⟩ := state_bounds h
  have hb : |x*u - f*(x*v)| ≤ 0.066*x^2+0.00362 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hf]
    linarith [mul_le_mul hx hu (abs_nonneg _) (by norm_num),
      mul_le_mul hf' hv (abs_nonneg _) (by positivity)]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.205)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (cross_budget (sq_nonneg x) hy)

theorem shell_polynomial {y w : ℝ} (h : 0 ≤ y) (h' : y ≤ 0.24)
    (hr : 0.23 ≤ y+w) :
    (0.365*y-1.04*y^2+0.0128)*w+0.205*(y-0.16)*y-0.00245 ≥ 0.000494 := by
  have hc : 0 ≤ 0.365*y - 1.04*y^2 + 0.0128 := by
    nlinarith [mul_le_mul_of_nonneg_right h' h]
  have he : 0 ≤ y*(y-0.192)^2 := mul_nonneg h (sq_nonneg _)
  linarith [mul_nonneg hc (sub_nonneg.mpr hr),sq_nonneg y]

theorem decay {a b c x v u : ℝ} (p : Box a b c)
    (lo : 0.23 ≤ x^2 + v^2) (hi : x^2 + v^2 ≤ 0.24) (hu : |u| ≤ 0.007) :
    rate x v (damp a b c x) u ≤ -0.000164 := by
  have hy := (state_bounds hi).2.2
  obtain ⟨hl,hf,hf'⟩ := bounds p hy
  have hux : 2*u*v ≤ 0.02*v^2 + 0.00245 := by
    have hsq : u^2 ≤ 0.007^2 :=
      by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ) ≤ 0.007)).mpr hu
    nlinarith [sq_nonneg (v-50*u)]
  have hcross := cross hi hu hf hf'
  have hpoly := shell_polynomial (sq_nonneg x) hy lo
  unfold rate
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg v)]

end Rotor.Trap
end


/-! No decomposition into intervals of monotone motion is needed after entry.
The theorem works on every given compact time interval for a.e. ODEs. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Rotor.Trap

/-- Last visit to the inner radius before first hitting the outer one. -/
theorem passage {R : ℝ → ℝ} {s t lo hi : ℝ}
    (hst : s ≤ t) (hc : ContinuousOn R (Icc s t)) (hl : R s ≤ lo)
    (hh : hi ≤ R t) (hlt : lo < hi) :
    ∃ l r, s ≤ l ∧ l ≤ r ∧ r ≤ t ∧ R l = lo ∧ R r = hi ∧
      ∀ u ∈ Icc l r, lo ≤ R u ∧ R u ≤ hi := by
  obtain ⟨r, hr⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc hi).exists_isLeast ⟨t, ⟨hst, le_rfl⟩, hh⟩
  have rs : s ≤ r := hr.1.1.1
  have rt : r ≤ t := hr.1.1.2
  have rh : hi ≤ R r := hr.1.2
  have cr := hc.mono (Icc_subset_Icc le_rfl rt)
  obtain ⟨y, ⟨sy, yr⟩, hy⟩ := intermediate_value_Icc rs cr
    (show hi ∈ Icc (R s) (R r) from ⟨hl.trans hlt.le,rh⟩)
  have ry : r ≤ y := hr.2 ⟨⟨sy,yr.trans rt⟩,hy.ge⟩
  have er : R r = hi := (le_antisymm ry yr) ▸ hy
  obtain ⟨l, hL⟩ := (cr.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc lo).exists_isGreatest ⟨s, ⟨le_rfl, rs⟩, hl⟩
  have sl : s ≤ l := hL.1.1.1
  have lr : l ≤ r := hL.1.1.2
  have ll : R l ≤ lo := hL.1.2
  have cl := cr.mono (Icc_subset_Icc sl le_rfl)
  obtain ⟨z, ⟨lz,zr⟩, hz⟩ := intermediate_value_Icc lr cl
    (show lo ∈ Icc (R l) (R r) from ⟨ll, hlt.le.trans rh⟩)
  have zl : z ≤ l := hL.2 ⟨⟨sl.trans lz,zr⟩,hz.le⟩
  have el : R l = lo := (le_antisymm lz zl) ▸ hz
  refine ⟨l,r,sl,lr,rt,el,er,?_⟩
  rintro u ⟨lu,ur⟩
  constructor
  · by_contra! hf
    have ul : u ≤ l := hL.2 ⟨⟨sl.trans lu,ur⟩,hf.le⟩
    exact hf.ne ((le_antisymm ul lu) ▸ el)
  · by_contra! hf
    have ru : r ≤ u := hr.2 ⟨⟨sl.trans lu,ur.trans rt⟩,hf.le⟩
    exact hf.ne' ((le_antisymm ur ru) ▸ er)

theorem energy_ac {x v : ℝ → ℝ} {s t : ℝ}
    (hx : AbsolutelyContinuousOnInterval x s t)
    (hv : AbsolutelyContinuousOnInterval v s t) :
    AbsolutelyContinuousOnInterval (fun u => energy (x u) (v u)) s t := by
  have h1 := (hx.mul hx).add (hv.mul hv)
  have h2 := ((hx.mul hx).mul (hx.mul hv)).const_mul (0.205 : ℝ)
  have h3 := (hx.mul hv).const_mul (0.205 * 0.16 : ℝ)
  apply ((h1.add h2).sub h3).congr
  intro u _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, energy]
  ring

theorem energy_deriv {x v : ℝ → ℝ} {t f u : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-x t - f*v t + u) t) :
    HasDerivAt (fun s => energy (x s) (v s)) (rate (x t) (v t) f u) t := by
  have h1 := (hx.pow 2).add (hv.pow 2)
  have h2 := (((hx.pow 2).sub_const 0.16).const_mul 0.205).mul (hx.mul hv)
  convert h1.add h2 using 1 <;> first | rfl | (simp only
    [rate, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]; ring)

set_option maxHeartbeats 750000 in
/-- The trapping theorem for the original scalar dynamics with external input,
which may include the second mode. The a.e. equation permits measurable input.
The ball of squared radius 0.23 enters a forward tube of squared radius 0.24. -/
theorem capture {x v u : ℝ → ℝ} {s t a b c : ℝ} (p : Box a b c)
    (hst : s ≤ t) (hx : AbsolutelyContinuousOnInterval x s t)
    (hv : AbsolutelyContinuousOnInterval v s t)
    (dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (v z) z ∧
      HasDerivAt v (-x z - damp a b c (x z)*v z + u z) z ∧ |u z| ≤ 0.007)
    (h₀ : x s^2 + v s^2 ≤ 0.23) :
    x t^2 + v t^2 < 0.24 := by
  let R := fun i => x i ^ 2 + v i ^ 2
  have hR : ContinuousOn R (Icc s t) := by
    rw [← uIcc_of_le hst]
    exact (hx.continuousOn.pow 2).add (hv.continuousOn.pow 2)
  by_contra! ht
  obtain ⟨l,r,sl,lr,rt,hl,hr,hband⟩ := passage hst hR h₀ ht (by norm_num)
  have subI := Icc_subset_Icc sl rt
  let E := fun i => -energy (x i) (v i)
  have hE : AbsolutelyContinuousOnInterval E l r := by
    exact (energy_ac hx hv).neg.mono (by rw [uIcc_of_le hst,uIcc_of_le lr]; exact subI)
  have hm : 0 ≤ E r - E l := by
    rw [← hE.integral_deriv_eq_sub]
    apply intervalIntegral.integral_nonneg_of_ae_restrict lr
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [dyn] with z hz hzr
    obtain ⟨h₁,h₂,h₃⟩ := hz (subI hzr)
    have hd : HasDerivAt E (-(rate (x z) (v z) (damp a b c (x z)) (u z))) z :=
      (energy_deriv h₁ h₂).neg
    change 0 ≤ deriv E z
    rw [hd.deriv]
    have he := decay p (hband z hzr).1 (hband z hzr).2 h₃
    linarith
  have hbl := abs_le.mp (band (hband l (left_mem_Icc.mpr lr)).2)
  have hbr := abs_le.mp (band (hband r (right_mem_Icc.mpr lr)).2)
  dsimp [E] at hm
  dsimp [R] at hl hr
  linarith

end Rotor.Trap
end

