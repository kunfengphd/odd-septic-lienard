import EdgeData

/-! The derivative is a single analytic function of the truncated root
coordinate on both sides of the edge. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Edge

variable {k : ℕ} {a d ρ : ℝ} {f B : ℝ → ℝ}

theorem axis_deriv (k : ℕ) (d ρ : ℝ) :
    HasDerivAt (axis k d) (-(d*((k:ℝ)*ρ^(k-1)))) ρ := by
  exact (((hasDerivAt_id' ρ).pow k).const_mul d).neg.congr_deriv (by rw [mul_one])

theorem coordinate_deriv (hk : 0 < k) (hd : 0 < d) (ha : a < 0) :
    HasDerivAt (coordinate k d)
      (1 / (-(d*((k:ℝ)*(coordinate k d a)^(k-1))))) a := by
  have hx := coordinate_on k hd ha
  apply HasDerivAt.of_comp_left (coordinate_cont hk d).continuousAt
    (axis_deriv k d _) (hasDerivAt_id a) (neg_ne_zero.mpr (by positivity))
  filter_upwards [gt_mem_nhds ha] with z hz
  exact axis_inv hk hd hz

theorem model_deriv (k : ℕ) (d : ℝ) (hf : DifferentiableAt ℝ f ρ) :
    HasDerivAt (model k d f)
      (d*(((k:ℝ)+1)*ρ^k)*f ρ + d*ρ^(k+1)*deriv f ρ) ρ := by
  apply ((((hasDerivAt_id' ρ).pow (k+1)).const_mul d).mul hf.hasDerivAt).congr_deriv
  simp

theorem inside_identity (hk : 0 < k) (hd : 0 < d) (hx : 0 < ρ) :
    (d*(((k:ℝ)+1)*ρ^k)*f ρ + d*ρ^(k+1)*deriv f ρ) *
      (1/(-(d*((k:ℝ)*ρ^(k-1))))) = response k f ρ := by
  have he : ρ^(k-1)*ρ = ρ^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hr : ρ^(k-1) ≠ 0 := by positivity
  unfold response slope
  field_simp
  rw [pow_succ,← he]
  ring

theorem Data.deriv_near (h : Data k d f B) :
    ∀ᶠ a in 𝓝 0, HasDerivAt B (response k f (coordinate k d a)) a := by
  have hf : ∀ᶠ x in 𝓝 0, AnalyticAt ℝ f x := h.analytic.eventually_analyticAt
  filter_upwards [eventually_eventually_nhds.mpr h.local_model,
    (coordinate_limit h.order h.scale).eventually hf] with a ha hx
  rcases lt_trichotomy a 0 with hl|rfl|hr
  · have h₁ := (model_deriv k d hx.differentiableAt).comp a
      (coordinate_deriv h.order h.scale hl)
    rw [inside_identity h.order h.scale (coordinate_on k h.scale hl)] at h₁
    exact h₁.congr_of_eventuallyEq ha
  · rw [coordinate_off h.order h.scale le_rfl,response,zero_mul]
    exact h.deriv_zero
  rw [coordinate_off h.order h.scale hr.le,response,zero_mul]
  apply (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [ha,lt_mem_nhds hr] with z hz hz'
  rw [hz,coordinate_off h.order h.scale (le_of_lt hz')]
  simp [model]

theorem Data.response_near (h : Data k d f B) :
    ∀ᶠ a in 𝓝 0, deriv B a = response k f (coordinate k d a) :=
  h.deriv_near.mono fun _ ha => ha.deriv

theorem Data.response_left (h : Data k d f B) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), deriv B (-(d*ρ^k)) = ρ * slope k f ρ := by
  filter_upwards [nhdsWithin_le_nhds ((axis_limit h.order d).eventually h.response_near),
    self_mem_nhdsWithin] with ρ hρ (hρ' : 0 < ρ)
  rw [coordinate_inv h.order h.scale hρ'.le] at hρ
  exact hρ

theorem Data.slope_analytic (h : Data k d f B) : AnalyticAt ℝ (slope k f) 0 := by
  have hf := h.analytic
  have hd := h.analytic.deriv
  unfold slope
  fun_prop

theorem Data.response_analytic (h : Data k d f B) : AnalyticAt ℝ (response k f) 0 :=
  analyticAt_id.mul h.slope_analytic

theorem Data.contDiff (h : Data k d f B) : ContDiffAt ℝ 1 B 0 := by
  have hv : ∀ᶠ a in 𝓝 0, ContinuousAt (response k f) (coordinate k d a) :=
    (coordinate_limit h.order h.scale).eventually
      (h.response_analytic.eventually_analyticAt.mono fun _ hh => hh.continuousAt)
  obtain ⟨s,hs,ho,h₀⟩ := mem_nhds_iff.mp (h.deriv_near.and hv)
  have hc : ContDiffOn ℝ 1 B s := by
    rw [contDiffOn_one_iff_derivWithin ho.uniqueDiffOn]
    refine ⟨fun _ ha => (hs ha).1.differentiableAt.differentiableWithinAt,?_⟩
    have hh : ContinuousOn (fun a => response k f (coordinate k d a)) s :=
      fun a ha => ((hs ha).2.comp (coordinate_cont h.order d).continuousAt).continuousWithinAt
    exact hh.congr fun a ha =>
      (hs ha).1.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ ha)
  exact hc.contDiffAt (ho.mem_nhds h₀)

end Rotor.Edge
end
