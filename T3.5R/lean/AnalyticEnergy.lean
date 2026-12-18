import AnalyticAxis
import Mathlib.Analysis.Analytic.Order

/-! Analytic endpoint ordinates and the energy displacement.
The ordinate of the forward hit is negative. Hence the energy difference
is the signed sum multiplied by a positive analytic function. -/
open Set Filter SignType
open scoped Topology ContDiff
noncomputable section
namespace Rotor.AnalyticFlow

variable {l : Tail} {z : Point} {p : Data} {s r u v σ : ℝ}

/-- Use normalized time on [0,1] so that both crossings are approached
from the left. The derivative at time 1 is the signed time times the ordinate. -/
theorem PhysicalHit.orientation (h : PhysicalHit l z s u) (hs : s ≠ 0) : s*u < 0 := by
  obtain ⟨x,_,hd,hx,hy,hn,hp⟩ := h
  have dx : HasDerivAt (fun j => (x j).1) u s := by
    have d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hd _ right_mem_uIcc)
    change HasDerivAt (fun j => (x j).1) ((x s).2 - friction l z.1 (x s).1) s at d
    simpa [hx,hy,friction,high_zero] using d
  let X := fun j => (x (j*s)).1
  have ds : HasDerivAt (fun j => j*s) s (1:ℝ) := by
    simpa using (hasDerivAt_id' (1:ℝ)).mul_const s
  have dX : HasDerivAt X (s*u) 1 := HasDerivAt.scomp_of_eq (1:ℝ) dx ds (by simp)
  have hX : X 1 = 0 := by simpa [X] using hx
  by_contra! ho
  have hpos : 0 < deriv X 1 := by
    rw [dX.deriv]
    exact ho.lt_of_ne (mul_ne_zero hs hn).symm
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hX
  have hh : ∀ᶠ j in 𝓝[<] (1:ℝ), X j < 0 := by
    filter_upwards [nhdsWithin_le_nhds he,self_mem_nhdsWithin] with j hj (hj' : j < 1)
    rw [← sign_eq_neg_one_iff,hj,sign_eq_neg_one_iff]
    exact sub_neg.mpr hj'
  obtain ⟨j,hj,hj'⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))).and hh).exists
  exact (hp j ⟨hj.1.le,hj.2⟩).not_ge hj'.le

/-- Only the sign of σ matters. -/
def duration (l : Tail) (σ : ℝ) (p : Data) :=
  Classical.epsilon (fun s => 0 < σ*s ∧ First l (peak l p) s)

def endpoint (l : Tail) (σ : ℝ) (p : Data) := ordinate l (duration l σ p) p

theorem duration_eq (h : First l (peak l p) s) (hs : 0 < σ*s) :
    duration l σ p = s := by
  have e : 0 < σ * duration l σ p ∧ First l (peak l p) (duration l σ p) :=
    Classical.epsilon_spec (p := fun q => 0 < σ*q ∧ First l (peak l p) q) ⟨s,hs,h⟩
  apply e.2.unique h
  by_contra! hn
  have k := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hn
  nlinarith [mul_pos e.1 hs]

theorem endpoint_eq (h : PhysicalHit l (peak l p) s u) (hs : 0 < σ*s) :
    endpoint l σ p = u := by
  obtain ⟨hf,he⟩ := physical_iff.mp h
  unfold endpoint
  rw [duration_eq hf hs]
  exact he

theorem endpoint_regular (ht : 0 < p.2) (h : PhysicalHit l (peak l p) s u)
    (hs : 0 < σ*s) :
    AnalyticAt ℝ (duration l σ) p ∧ AnalyticAt ℝ (endpoint l σ) p := by
  obtain ⟨T,hT,hc,hx,hf⟩ := first_ordinate ht (physical_iff.mp h).1
  have htp : 0 < σ * T p := by rw [hT]; exact hs
  have he : ∀ᶠ w in 𝓝 p, 0 < σ * T w :=
    (show ContinuousAt (fun w => σ * T w) p from continuousAt_const.mul hc.continuousAt).eventually
      (eventually_gt_nhds htp)
  have htime : T =ᶠ[𝓝 p] duration l σ := by
    filter_upwards [hf,he] with w hw hw'
    exact (duration_eq hw hw').symm
  refine ⟨hc.analyticAt.congr htime,hx.analyticAt.congr ?_⟩
  filter_upwards [htime] with w hw
  exact congrArg (fun j => ordinate l j w) hw

def upper (l : Tail) := endpoint l (-1)
def lower (l : Tail) := endpoint l 1

theorem endpoints (hp : p ∈ domain l) :
    0 < upper l p ∧ lower l p < 0 ∧ AnalyticAt ℝ (upper l) p ∧
      AnalyticAt ℝ (lower l) p ∧ displacement l p = upper l p + lower l p := by
  obtain ⟨ht,s,r,u,v,hs,hr,h,k,hd⟩ := graph_iff.mpr (show p ∈ domain l ∧
    displacement l p = displacement l p from ⟨hp,rfl⟩)
  have ha : 0 < (-1:ℝ)*s := by simpa using hs
  have hb : 0 < (1:ℝ)*r := by simpa using hr
  have hu : upper l p = u := endpoint_eq h ha
  have hv : lower l p = v := endpoint_eq k hb
  refine ⟨?_,?_,(endpoint_regular ht h ha).2,(endpoint_regular ht k hb).2,?_⟩
  · rw [hu]
    by_contra! hn
    exact (h.orientation hs.ne).not_ge (mul_nonneg_of_nonpos_of_nonpos hs.le hn)
  · rw [hv]
    by_contra! hn
    exact (k.orientation hr.ne').not_ge (mul_nonneg hr.le hn)
  · rw [hu,hv,hd]

theorem endpoints_analytic (l : Tail) :
    AnalyticOnNhd ℝ (upper l) (domain l) ∧ AnalyticOnNhd ℝ (lower l) (domain l) :=
  ⟨fun _ hp => (endpoints hp).2.2.1,fun _ hp => (endpoints hp).2.2.2.1⟩

def energy (l : Tail) (p : Data) := (upper l p ^ 2 - lower l p ^ 2) / 2
def factor (l : Tail) (p : Data) := (upper l p - lower l p) * (1/2)

theorem energy_eq (h : PhysicalHit l (peak l p) s u) (k : PhysicalHit l (peak l p) r v)
    (hs : s < 0) (hr : 0 < r) : energy l p = (u^2-v^2)/2 := by
  unfold energy upper lower
  rw [endpoint_eq h (by simpa using hs),endpoint_eq k (by simpa using hr)]

theorem factor_positive (hp : p ∈ domain l) : 0 < factor l p := by
  obtain ⟨hu,hv,_⟩ := endpoints hp
  exact mul_pos (sub_pos.mpr (hv.trans hu)) (by norm_num)

theorem factor_analytic (l : Tail) : AnalyticOnNhd ℝ (factor l) (domain l) := by
  intro p hp
  obtain ⟨_,_,hu,hv,_⟩ := endpoints hp
  exact (hu.sub hv).mul analyticAt_const

theorem energy_factor (hp : p ∈ domain l) :
    energy l p = factor l p * displacement l p := by
  rw [(endpoints hp).2.2.2.2]
  unfold energy factor
  ring

theorem energy_analytic (l : Tail) : AnalyticOnNhd ℝ (energy l) (domain l) := by
  intro p hp
  apply ((factor_analytic l p hp).mul (displacement_analytic l p hp)).congr
  filter_upwards [(domain_open l).mem_nhds hp] with q hq
  exact (energy_factor hq).symm

theorem energy_zero_iff (hp : p ∈ domain l) :
    energy l p = 0 ↔ displacement l p = 0 := by
  rw [energy_factor hp,mul_eq_zero]
  exact or_iff_right (factor_positive hp).ne'

theorem energy_pos_iff (hp : p ∈ domain l) :
    0 < energy l p ↔ 0 < displacement l p := by
  rw [energy_factor hp]
  exact mul_pos_iff_of_pos_left (factor_positive hp)

theorem energy_neg_iff (hp : p ∈ domain l) :
    energy l p < 0 ↔ displacement l p < 0 := by
  rw [energy_factor hp]
  exact ⟨fun h => lt_of_not_ge fun hn => h.not_ge (mul_nonneg (factor_positive hp).le hn),
    fun h => mul_neg_of_pos_of_neg (factor_positive hp) h⟩

/-- Multiplicities agree on every analytic one-dimensional slice, including
the case of a function vanishing identically near the parameter value. -/
theorem energy_order {γ : ℝ → Data} {t : ℝ} (hγ : AnalyticAt ℝ γ t)
    (hp : γ t ∈ domain l) :
    analyticOrderAt (energy l ∘ γ) t = analyticOrderAt (displacement l ∘ γ) t := by
  have hf := (factor_analytic l (γ t) hp).comp hγ
  have hd := (displacement_analytic l (γ t) hp).comp hγ
  have he : energy l ∘ γ =ᶠ[𝓝 t] (factor l ∘ γ) * (displacement l ∘ γ) := by
    filter_upwards [hγ.continuousAt.eventually ((domain_open l).mem_nhds hp)] with x hx
    exact energy_factor hx
  rw [analyticOrderAt_congr he,analyticOrderAt_mul hf hd,
    hf.analyticOrderAt_eq_zero.mpr (factor_positive hp).ne',zero_add]

theorem energy_height_order {k : Knobs} {t : ℝ} (hp : (k,t) ∈ domain l) :
    analyticOrderAt (fun j => energy l (k,j)) t =
      analyticOrderAt (fun j => displacement l (k,j)) t :=
  energy_order (γ := fun j => (k,j)) (t := t)
    (show ContDiffAt ℝ ω (fun j => (k,j)) t by fun_prop).analyticAt hp

end Rotor.AnalyticFlow
