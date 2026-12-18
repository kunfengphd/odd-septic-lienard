import RotorFlight
import Chains
import RotorCapture

/-! Direct estimates for both modes. No convolution formula is needed.
The result holds on the full interval of any given absolutely continuous
solution, with a.e. dynamics and separate measurable disturbances. -/
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Rotor.Trap

/-- Algebraic verification on the whole calibration range without gridding. -/
theorem damping_uniform {a b c x : ℝ} (p : Box a b c) (h : |x| ≤ 2.2) :
    |damp a b c x| ≤ 2.6 := by
  have hx : x^2 ≤ 4.84 := by
    have := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 2.2)).mpr h
    rw [sq_abs] at this
    linarith
  have hl : 0 ≤ (x^2-3)^2*(7*x^2+7.495) := by positivity
  unfold damp
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hl,sq_nonneg x,p.hc,
      mul_le_mul_of_nonneg_right p.ha (show 0 ≤ x^4 by positivity),
      mul_le_mul_of_nonneg_right p.hb (sq_nonneg x)]
  · linarith only [hx,sq_nonneg (x^2-4.84),p.hc',
      mul_le_mul_of_nonneg_right p.ha' (show 0 ≤ x^4 by positivity),
      mul_le_mul_of_nonneg_right p.hb' (sq_nonneg x),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]

def auxE (w y : ℝ) := (y+0.175*w)^2 + 12.219375*w^2
def auxRate (w y q : ℝ) := -0.35*auxE w y + 2*q*(y+0.175*w)

theorem aux_decay {w y q : ℝ} (h : 0.0784 ≤ auxE w y) (hq : |q| ≤ 0.0475) :
    auxRate w y q ≤ 0 := by
  have hsq := (sq_le_sq₀ (abs_nonneg q) (by norm_num : (0:ℝ) ≤ 0.0475)).mpr hq
  rw [sq_abs] at hsq
  unfold auxRate auxE
  unfold auxE at h
  linarith [sq_nonneg (0.175*(y+0.175*w)-q), sq_nonneg w]

theorem aux_ac {w y : ℝ → ℝ} {s t : ℝ}
    (hw : AbsolutelyContinuousOnInterval w s t) (hy : AbsolutelyContinuousOnInterval y s t) :
    AbsolutelyContinuousOnInterval (fun z => auxE (w z) (y z)) s t := by
  have hz := hy.add (hw.const_mul 0.175)
  apply ((hz.mul hz).add ((hw.mul hw).const_mul 12.219375)).congr
  intro z _
  simp only [auxE, sq, Pi.add_apply, Pi.mul_apply]

theorem aux_deriv {w y : ℝ → ℝ} {z q : ℝ} (hw : HasDerivAt w (y z) z)
    (hy : HasDerivAt y (-0.35*y z-12.25*w z+q) z) :
    HasDerivAt (fun i => auxE (w i) (y i)) (auxRate (w z) (y z) q) z := by
  have h₁ := (hy.add (hw.const_mul 0.175)).pow 2
  have h₂ := (hw.pow 2).const_mul 12.219375
  convert h₁.add h₂ using 1 <;> first | rfl | (simp only
    [auxRate, auxE, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub]; ring)

theorem aux_trap {w y q : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hw : AbsolutelyContinuousOnInterval w s t) (hy : AbsolutelyContinuousOnInterval y s t)
    (dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt w (y z) z ∧
      HasDerivAt y (-0.35*y z-12.25*w z+q z) z ∧ |q z| ≤ 0.0475)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) :
    auxE (w t) (y t) ≤ 0.0784 := by
  let R := fun i => auxE (w i) (y i)
  have ac : AbsolutelyContinuousOnInterval R s t := aux_ac hw hy
  by_contra! ht
  obtain ⟨l,r,sl,lr,rt,hl,hr,hband⟩ := passage hst
    (show ContinuousOn R (Icc s t) by rw [← uIcc_of_le hst]; exact ac.continuousOn)
    h₀ (le_refl (R t)) ht
  have subI := Icc_subset_Icc sl rt
  have hE : AbsolutelyContinuousOnInterval (-R) l r :=
    ac.neg.mono (by rw [uIcc_of_le hst,uIcc_of_le lr]; exact subI)
  have hm : 0 ≤ (-R) r - (-R) l := by
    rw [← hE.integral_deriv_eq_sub]
    apply intervalIntegral.integral_nonneg_of_ae_restrict lr
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [dyn] with z hz hzr
    obtain ⟨h₁,h₂,h₃⟩ := hz (subI hzr)
    have hd : HasDerivAt (-R) (-(auxRate (w z) (y z) (q z))) z := (aux_deriv h₁ h₂).neg
    change 0 ≤ deriv (-R) z
    rw [hd.deriv]
    exact neg_nonneg.mpr (aux_decay (hband z hzr).1 h₃)
  simp only [Pi.neg_apply,hl,hr] at hm
  change 0.0784 < R t at ht
  linarith

theorem feed_bound {v f : ℝ} (hv : |v| ≤ 3) (hf : |f| ≤ 0.0025) :
    |-0.015*v+f| ≤ 0.0475 := by
  simp only [abs_le] at *
  constructor <;> linarith

theorem feedback {w y f : ℝ} (he : auxE w y ≤ 0.0784) (hf : |f| ≤ 0.0025) :
    |0.015*y+f| ≤ 0.007 := by
  unfold auxE at he
  have hw : |w| ≤ 0.081 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (w-0.081),sq_nonneg (w+0.081),
      sq_nonneg (y+0.175*w)]
  have hz : |y+0.175*w| ≤ 0.28 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg w,sq_nonneg (y+0.175*w-0.28),
      sq_nonneg (y+0.175*w+0.28)]
  simp only [abs_le] at *
  constructor <;> linarith

/-- The two-mode system from Methods. The two forces need not be periodic. -/
structure System (a b c : ℝ) (x v w y f₁ f₂ : ℝ → ℝ) (s t : ℝ) : Prop where
  ord : s ≤ t
  acX : AbsolutelyContinuousOnInterval x s t
  acV : AbsolutelyContinuousOnInterval v s t
  acW : AbsolutelyContinuousOnInterval w s t
  acY : AbsolutelyContinuousOnInterval y s t
  dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (v z) z ∧
    HasDerivAt v (-x z-damp a b c (x z)*v z+(0.015*y z+f₁ z)) z ∧
    HasDerivAt w (y z) z ∧
    HasDerivAt y (-0.35*y z-12.25*w z+(-0.015*v z+f₂ z)) z ∧
    |f₁ z| ≤ 0.0025 ∧ |f₂ z| ≤ 0.0025

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s t : ℝ}

theorem System.restrict (h : System a b c x v w y f₁ f₂ s t)
    {l r : ℝ} (sl : s ≤ l) (lr : l ≤ r) (rt : r ≤ t) :
    System a b c x v w y f₁ f₂ l r := by
  have hsub : [[l,r]] ⊆ [[s,t]] := by
    rw [uIcc_of_le h.ord, uIcc_of_le lr]
    exact Icc_subset_Icc sl rt
  refine ⟨lr,h.acX.mono hsub,h.acV.mono hsub,h.acW.mono hsub,h.acY.mono hsub,?_⟩
  filter_upwards [h.dyn] with z hz hzr
  exact hz (Icc_subset_Icc sl rt hzr)

theorem System.energy (h : System a b c x v w y f₁ f₂ s t)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (bound : ∀ z ∈ Icc s t, |v z| ≤ 3) :
    auxE (w t) (y t) ≤ 0.0784 := by
  apply aux_trap (q := fun z => -0.015*v z+f₂ z) h.ord h.acW h.acY _ h₀
  filter_upwards [h.dyn] with z hz hzr
  obtain ⟨_,_,hw,hy,_,hf⟩ := hz hzr
  exact ⟨hw,hy,feed_bound (bound z hzr) hf⟩

/-- First-mode law on any prebound on which the speed limit holds. -/
theorem System.scalar (h : System a b c x v w y f₁ f₂ s t)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (bound : ∀ z ∈ Icc s t, |v z| ≤ 3) :
    ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (v z) z ∧
    HasDerivAt v (-x z-damp a b c (x z)*v z+(0.015*y z+f₁ z)) z ∧
    |0.015*y z+f₁ z| ≤ 0.007 := by
  filter_upwards [h.dyn] with z hz hzr
  obtain ⟨hx,hv,_,_,hf,_⟩ := hz hzr
  have e := (h.restrict le_rfl hzr.1 hzr.2).energy h₀
    (fun i hi => bound i (Icc_subset_Icc le_rfl hzr.2 hi))
  exact ⟨hx,hv,feedback e hf⟩

/-- A first-hit argument eliminates any speed assumption after entry. -/
theorem System.captured (h : System a b c x v w y f₁ f₂ s t) (p : Box a b c)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (start : x s^2 + v s^2 ≤ 0.23) :
    x t^2 + v t^2 < 0.24 := by
  let R := fun i => x i^2 + v i^2
  have hc : ContinuousOn R (Icc s t) := by
    rw [← uIcc_of_le h.ord]
    exact (h.acX.continuousOn.pow 2).add (h.acV.continuousOn.pow 2)
  by_contra! ht
  obtain ⟨r,hr⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc 0.24).exists_isLeast ⟨t, ⟨h.ord,le_rfl⟩, ht⟩
  have sr : s ≤ r := hr.1.1.1
  have rt : r ≤ t := hr.1.1.2
  have rh : 0.24 ≤ R r := hr.1.2
  obtain ⟨z, ⟨sz,zr⟩, hz⟩ := intermediate_value_Icc sr
    (hc.mono (Icc_subset_Icc le_rfl rt)) (show 0.24 ∈ Icc (R s) (R r)
      from ⟨start.trans (by norm_num),rh⟩)
  have prebound : ∀ i ∈ Icc s z, |v i| ≤ 3 := by
    rintro i ⟨si,iz⟩
    have e : R i ≤ 0.24 := by
      by_contra! bad
      have ri : r ≤ i := hr.2 ⟨⟨si,iz.trans (zr.trans rt)⟩,bad.le⟩
      exact bad.ne' ((le_antisymm iz (zr.trans ri)) ▸ hz)
    dsimp [R] at e
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v i-3),sq_nonneg (v i+3)]
  have H := h.restrict le_rfl sz (zr.trans rt)
  exact hz.not_lt (capture (u := fun i => 0.015*y i+f₁ i)
    p sz H.acX H.acV (H.scalar h₀ prebound) start)

end Rotor.Trap
end


/-! The last reference arc in each low chain ends at rest with |x| ≤ 0.5.
This second, slightly wider certificate also admits that state. -/
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Rotor.Trap.Strip
theorem bounds {a b c x : ℝ} (h : Box a b c) (hx : x^2 ≤ 0.26) :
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

theorem state_bounds {x v : ℝ} (h : x^2 + v^2 ≤ 0.26) :
    |x| ≤ 0.51 ∧ |x*v| ≤ 0.13 ∧ x^2 ≤ 0.26 := by
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [sq_nonneg (x-v), sq_nonneg (x+v), sq_nonneg (x-0.51), sq_nonneg (x+0.51)]

theorem band {x v : ℝ} (h : x^2 + v^2 ≤ 0.26) :
    |energy x v - (x^2 + v^2)| ≤ 0.005 := by
  obtain ⟨_, hv, hy⟩ := state_bounds h
  have ha : |x^2-0.16| ≤ 0.16 := abs_le.mpr ⟨by nlinarith, by linarith⟩
  unfold energy
  rw [add_sub_cancel_left, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<0.205), abs_mul]
  linarith [mul_le_mul ha hv (abs_nonneg _) (by norm_num)]

theorem cross_budget {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.26) :
    0.205 * |y-0.16| * (0.0715*y+0.0037) ≤ 0.000457 := by
  rcases le_total y 0.16 with h | h
  · rw [abs_of_nonpos (by linarith : y - 0.16 ≤ 0)]
    nlinarith [sq_nonneg (y-0.053)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - 0.16)]
    nlinarith [mul_le_mul_of_nonneg_right h1 h0]

theorem cross {x v f u : ℝ} (h : x^2 + v^2 ≤ 0.26) (hu : |u| ≤ 0.007)
    (hf : 0 ≤ f) (hf' : f ≤ 0.55*x^2 + 0.001) :
    0.205*(x^2-0.16)*(x*u-f*(x*v)) ≤ 0.000457 := by
  obtain ⟨hx,hv,hy⟩ := state_bounds h
  have hb : |x*u - f*(x*v)| ≤ 0.0715*x^2+0.0037 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hf]
    linarith [mul_le_mul hx hu (abs_nonneg _) (by norm_num),
      mul_le_mul hf' hv (abs_nonneg _) (by positivity)]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.205)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (cross_budget (sq_nonneg x) hy)

theorem shell_polynomial {y w : ℝ} (h : 0 ≤ y) (h' : y ≤ 0.26)
    (hr : 0.23 ≤ y+w) :
    (0.365*y-1.04*y^2+0.0128)*w+0.205*(y-0.16)*y-0.00245 ≥ 0.000494 := by
  have hc : 0 ≤ 0.365*y - 1.04*y^2 + 0.0128 := by
    nlinarith [mul_le_mul_of_nonneg_right h' h]
  have he : 0 ≤ y*(y-0.192)^2 := mul_nonneg h (sq_nonneg _)
  linarith [mul_nonneg hc (sub_nonneg.mpr hr),sq_nonneg y]

theorem decay {a b c x v u : ℝ} (p : Box a b c)
    (lo : 0.23 ≤ x^2 + v^2) (hi : x^2 + v^2 ≤ 0.26) (hu : |u| ≤ 0.007) :
    rate x v (damp a b c x) u ≤ -0.000037 := by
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


/-- An a.e. scalar barrier valid also for trajectories starting at the threshold. -/
theorem barrier {R : ℝ → ℝ} {s t L : ℝ} (hst : s ≤ t)
    (ac : AbsolutelyContinuousOnInterval R s t) (base : R s ≤ L)
    (law : ∀ᵐ z, z ∈ Icc s t → L ≤ R z → deriv R z ≤ 0) :
    R t ≤ L := by
  by_contra! ht
  obtain ⟨l,r,sl,lr,rt,hl,hr,hband⟩ := passage hst
    (show ContinuousOn R (Icc s t) by rw [← uIcc_of_le hst]; exact ac.continuousOn)
    base (le_refl (R t)) ht
  have subI := Icc_subset_Icc sl rt
  have hE : AbsolutelyContinuousOnInterval R l r :=
    ac.mono (by rw [uIcc_of_le hst,uIcc_of_le lr]; exact subI)
  have hm : R r - R l ≤ 0 := by
    rw [← hE.integral_deriv_eq_sub]
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg_of_ae_restrict lr
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [law] with z hz hzr
    exact neg_nonneg.mpr (hz (subI hzr) (hband z hzr).1)
  linarith

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s t : ℝ}

theorem controlled (h : System a b c x v w y f₁ f₂ s t) (p : Box a b c)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (he : energy (x s) (v s) ≤ 0.25)
    (tube : ∀ i ∈ Icc s t, x i^2 + v i^2 ≤ 0.26) :
    energy (x t) (v t) ≤ 0.25 := by
  have bound : ∀ z ∈ Icc s t, |v z| ≤ 3 := by
    intro z hz
    rw [abs_le]
    constructor <;> nlinarith [tube z hz, sq_nonneg (v z-3),sq_nonneg (v z+3)]
  apply barrier h.ord (energy_ac h.acX h.acV) he
  filter_upwards [h.scalar h₀ bound] with z hz hzt hzE
  obtain ⟨h₁,h₂,h₃⟩ := hz hzt
  change deriv (fun i => energy (x i) (v i)) z ≤ 0
  rw [(energy_deriv h₁ h₂).deriv]
  have lo : 0.23 ≤ x z^2 + v z^2 := by
    change 0.25 ≤ energy (x z) (v z) at hzE
    linarith [(abs_le.mp (band (tube z hzt))).2]
  exact (decay p lo (tube z hzt) h₃).trans (by norm_num)

theorem never_exit (h : System a b c x v w y f₁ f₂ s t) (p : Box a b c)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (he : energy (x s) (v s) ≤ 0.25)
    (start : x s^2 + v s^2 ≤ 0.25) : x t^2 + v t^2 < 0.26 := by
  let R := fun i => x i^2 + v i^2
  have hc : ContinuousOn R (Icc s t) := by
    rw [← uIcc_of_le h.ord]
    exact (h.acX.continuousOn.pow 2).add (h.acV.continuousOn.pow 2)
  by_contra! ht
  obtain ⟨r,hr⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc 0.26).exists_isLeast ⟨t, ⟨h.ord,le_rfl⟩, ht⟩
  have sr : s ≤ r := hr.1.1.1
  have rt : r ≤ t := hr.1.1.2
  have rh : 0.26 ≤ R r := hr.1.2
  obtain ⟨z, ⟨sz,zr⟩, hz⟩ := intermediate_value_Icc sr
    (hc.mono (Icc_subset_Icc le_rfl rt)) (show 0.26 ∈ Icc (R s) (R r)
      from ⟨start.trans (by norm_num),rh⟩)
  have prebound : ∀ i ∈ Icc s z, x i^2 + v i^2 ≤ 0.26 := by
    rintro i ⟨si,iz⟩
    change R i ≤ 0.26
    by_contra! bad
    have ri : r ≤ i := hr.2 ⟨⟨si,iz.trans (zr.trans rt)⟩,bad.le⟩
    exact bad.ne' ((le_antisymm iz (zr.trans ri)) ▸ hz)
  have low := controlled (h.restrict le_rfl sz (zr.trans rt)) p h₀ he prebound
  have near := (abs_le.mp (band (prebound z (right_mem_Icc.mpr sz)))).1
  dsimp [R] at hz
  linarith

theorem confined (h : System a b c x v w y f₁ f₂ s t) (p : Box a b c)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (he : energy (x s) (v s) ≤ 0.25)
    (start : x s^2 + v s^2 ≤ 0.25) : |20*x t| ≤ 10 := by
  have low : ∀ i ∈ Icc s t, energy (x i) (v i) ≤ 0.25 := by
    intro i hi
    apply controlled (h.restrict le_rfl hi.1 hi.2) p h₀ he
    intro j hj
    exact (never_exit (h.restrict le_rfl hj.1 (hj.2.trans hi.2)) p h₀ he start).le
  have ac : AbsolutelyContinuousOnInterval (fun i => x i^2) s t := by
    simp only [sq]
    exact h.acX.mul h.acX
  have H : x t^2 ≤ 0.25 := by
    apply barrier h.ord ac (show x s^2 ≤ 0.25 by nlinarith)
    filter_upwards [h.dyn] with z hz hzt hzx
    change 0.25 ≤ x z^2 at hzx
    have hxv : x z * v z ≤ 0 := by
      by_contra! bad
      have hu := low z hzt
      unfold energy at hu
      have hp : 0 < 0.205*(x z^2-0.16)*(x z*v z) :=
        mul_pos (mul_pos (by norm_num) (by linarith)) bad
      linarith [sq_nonneg (v z)]
    change deriv (x ^ 2) z ≤ 0
    rw [((hz hzt).1.pow 2).deriv]
    norm_num
    linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x t-0.5),sq_nonneg (x t+0.5)]

/-- After the final low turn the displacement bound holds at every later
time in the solution interval, even for infinitely many subsequent turns. -/
theorem final_turn (h : System a b c x v w y f₁ f₂ s t) (p : Box a b c)
    (h₀ : auxE (w s) (y s) ≤ 0.0784) (hv : v s = 0) (hx : |x s| ≤ 0.5) :
    ∀ i ∈ Icc s t, |20*x i| ≤ 10 := by
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.5)).mpr hx
  rw [sq_abs] at hsq
  intro i hi
  apply confined (h.restrict le_rfl hi.1 hi.2) p h₀
  · simp only [energy,hv,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    linarith
  · rw [hv]
    linarith

end Rotor.Trap.Strip
end

/-! A physical interpretation of the two low chains. The remaining hypotheses
are geometric single-flight comparisons, without a flight time estimate or
a post-entry hypothesis. All claims refer to a given finite solution. -/
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

structure Leg (x v : ℝ → ℝ) (s t : ℝ) : Prop where
  ord : s ≤ t
  rect : ∀ z ∈ Icc s t, |x z| ≤ 2.2 ∧ |v z| ≤ 3 ∧ 0.20 ≤ x z^2 + v z^2
  orient : (∀ z ∈ Icc s t, 0 ≤ v z) ∨ (∀ z ∈ Icc s t, v z ≤ 0)

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s t T : ℝ}

theorem Leg.duration (L : Leg x v s t) (p : Box a b c)
    (h : System a b c x v w y f₁ f₂ s t) (aux : auxE (w s) (y s) ≤ 0.0784) :
    t - s ≤ 35.2 ∧ auxE (w t) (y t) ≤ 0.0784 := by
  have hb := fun z hz => (L.rect z hz).2.1
  have hd := h.scalar aux hb
  refine ⟨?_,h.energy aux hb⟩
  rcases L.orient with h₁ | h₂
  · apply flight (g := fun z => damp a b c (x z)) (u := fun z => 0.015*y z+f₁ z)
      h.ord h.acX h.acV
    · exact fun z hz => ⟨(L.rect z hz).1, h₁ z hz, (L.rect z hz).2.2⟩
    filter_upwards [hd] with z hz hz'
    obtain ⟨h₃,h₄,h₅⟩ := hz hz'
    exact ⟨h₃,h₄,damping_uniform p (L.rect z hz').1,h₅⟩
  · apply flight (g := fun z => damp a b c (x z)) (u := fun z => -(0.015*y z+f₁ z))
      h.ord h.acX.neg h.acV.neg
    · intro z hz
      simp only [Pi.neg_apply, abs_neg, neg_nonneg, neg_sq]
      exact ⟨(L.rect z hz).1,h₂ z hz,(L.rect z hz).2.2⟩
    filter_upwards [hd] with z hz hz'
    obtain ⟨h₃,h₄,h₅⟩ := hz hz'
    refine ⟨h₃.neg,?_,damping_uniform p (L.rect z hz').1,by simpa only [abs_neg] using h₅⟩
    convert h₄.neg using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

def Ended (x v : ℝ → ℝ) (t : ℝ) (r : ℤ) : Prop :=
  x t^2 + v t^2 ≤ 0.23 ∨ (v t = 0 ∧ 100000000 * |x t| ≤ (r:ℝ))

theorem Ended.mono {r q : ℤ} (h : Ended x v t r) (hr : r < q) :
    Ended x v t q := by
  rcases h with h | ⟨hv,hx⟩
  · exact Or.inl h
  exact Or.inr ⟨hv,hx.trans (by exact_mod_cast hr.le)⟩

/-- A comparison is needed only at an actual rest state that has not been captured.
There must be enough time remaining in the solution to cover a full leg. -/
def Comparison (x v : ℝ → ℝ) (T : ℝ) (row : Arc) : Prop :=
  ∀ s, 0 ≤ s → s+35.2 ≤ T → 0.23 < x s^2 + v s^2 → v s = 0 →
    100000000 * |x s| ≤ (row.src:ℝ) →
    ∃ t, t ≤ T ∧ Leg x v s t ∧ Ended x v t row.hi

def Reached (x v w y : ℝ → ℝ) (T : ℝ) (n : ℕ) (r : ℤ) : Prop :=
  T < 35.2 * (n:ℝ) ∨ ∃ s, 0 ≤ s ∧ s ≤ T ∧ s ≤ 35.2*(n:ℝ) ∧
    auxE (w s) (y s) ≤ 0.0784 ∧ Ended x v s r

theorem route_step (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    {row : Arc} (cmp : Comparison x v T row) : OneStep (Reached x v w y T) row := by
  intro n hn
  by_cases he : T < 35.2 * ((n+1:ℕ):ℝ)
  · exact Or.inl he
  push Not at he
  rw [Nat.cast_add,Nat.cast_one] at he
  rcases hn with ht | ⟨s,hs,hsT,hsn,haux,hend⟩
  · linarith
  right
  rw [Nat.cast_add,Nat.cast_one]
  by_cases hit : x s^2 + v s^2 ≤ 0.23
  · exact ⟨s,hs,hsT,by linarith,haux,Or.inl hit⟩
  obtain ⟨hv,hx⟩ := Or.resolve_left hend hit
  obtain ⟨t,htT,L,hstop⟩ := cmp s hs (by linarith) (lt_of_not_ge hit) hv hx
  obtain ⟨dt,ht⟩ := L.duration p (h.restrict hs L.ord htT) haux
  exact ⟨t,hs.trans L.ord,htT,by linarith,ht,hstop⟩

theorem low_route (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0) {rows : List Arc} {start : ℤ}
    (linksOK : links 50000000 start rows = true)
    (initial : ∃ s, s ≤ T ∧ Leg x v 0 s ∧ Ended x v s start)
    (cmp : ∀ row ∈ rows, Comparison x v T row)
    (time : 35.2*((1+rows.length:ℕ):ℝ) ≤ T) :
    ∀ i ∈ Icc (35.2*((1+rows.length:ℕ):ℝ)) T, |20*x i| ≤ 10 := by
  obtain ⟨s,hsT,L,hend⟩ := initial
  obtain ⟨ds,hs⟩ := L.duration p (h.restrict le_rfl L.ord hsT)
    (by norm_num [auxE,hw,hy])
  have init : Reached x v w y T 1 start :=
    Or.inr ⟨s,L.ord,hsT,by rw [Nat.cast_one]; linarith,hs,hend⟩
  have weak : ∀ n r q, r < q → Reached x v w y T n r → Reached x v w y T n q := by
    rintro n r q hr (ht | ⟨t,ht,h₁,h₂,h₃,h₄⟩)
    · exact Or.inl ht
    exact Or.inr ⟨t,ht,h₁,h₂,h₃,h₄.mono hr⟩
  have final := advance weak linksOK (fun row hr => route_step p h (cmp row hr)) init
  obtain ⟨t,ht,htT,htn,aux,last⟩ := Or.resolve_left final (not_lt.mpr time)
  intro i hi
  have ti := htn.trans hi.1
  have H := h.restrict ht ti hi.2
  rcases last with hit | ⟨hv,hx⟩
  · exact (displacement (H.captured p aux hit)).le.trans (by norm_num)
  · have hx' : |x t| ≤ 0.5 := by norm_num at hx; linarith
    exact Strip.final_turn H p aux hv hx' i (right_mem_Icc.mpr ti)

theorem low_A (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ s, s ≤ T ∧ Leg x v 0 s ∧ Ended x v s 175800000)
    (cmp : ∀ row ∈ smallA40.steps, Comparison x v T row)
    (time : 1232 ≤ T) : ∀ i ∈ Icc 1232 T, |20*x i| ≤ 10 := by
  have e : 35.2*((1+smallA40.steps.length:ℕ):ℝ) = 1232 := by
    rw [show smallA40.steps.length = 34 by rfl]; norm_num
  have l := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp smallA40_checked).1).1
  rw [← e] at time ⊢
  exact low_route p h hw hy l initial cmp time

theorem low_B (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ s, s ≤ T ∧ Leg x v 0 s ∧ Ended x v s 220000000)
    (cmp : ∀ row ∈ smallB40.steps, Comparison x v T row)
    (time : 880 ≤ T) : ∀ i ∈ Icc 880 T, |20*x i| ≤ 10 := by
  have e : 35.2*((1+smallB40.steps.length:ℕ):ℝ) = 880 := by
    rw [show smallB40.steps.length = 24 by rfl]; norm_num
  have l := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp smallB40_checked).1).1
  rw [← e] at time ⊢
  exact low_route p h hw hy l initial cmp time

end Rotor.Trap
end
