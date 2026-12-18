import WLeadCompact

/-! The second variation of the averaged double-root branch in an arbitrary
direction (u,v). The stationarity equation eliminates the derivative of
the peak from the first variation. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint
open WLead Drift.Compact

variable {p u v : ℝ} {C Z : ℝ → ℝ}

theorem mean_first (hc : AnalyticAt ℝ C 0) (hz : AnalyticAt ℝ Z 0)
    (hf : ∀ᶠ r in 𝓝 (0:ℝ), let G := cubic p (a p+r*u) (b p+r*v) (C r)
                          G (Z r) = 0 ∧ deriv G (Z r) = 0) :
    deriv C =ᶠ[𝓝 0] fun r => -(3/4*v*Z r + 5/8*u*Z r^2) := by
  let G := fun r => cubic p (a p+r*u) (b p+r*v) (C r)
  have hr : ∀ᶠ r in 𝓝 (0:ℝ), G r (Z r) = 0 := hf.mono fun _ h => h.1
  filter_upwards [hr.eventually_nhds,hf,hc.eventually_analyticAt,hz.eventually_analyticAt]
    with r hr' hs hc' hz'
  have ht : deriv (G r) (Z r) = 0 := hs.2
  have dx := hz'.differentiableAt.hasDerivAt
  have dA := (((hasDerivAt_id' r).mul_const u).const_add (a p)).const_mul (5/8)
  have dB := (((hasDerivAt_id' r).mul_const v).const_add (b p)).const_mul (3/4)
  have d := ((hc'.differentiableAt.hasDerivAt.add (dB.mul dx)).add (dA.mul (dx.pow 2))).add
    ((dx.pow 3).const_mul (35/64*p))
  have h : HasDerivAt (fun t => G t (Z t))
      (deriv C r + (3/4*v*Z r + 5/8*u*Z r^2) + deriv (G r) (Z r)*deriv Z r) r := by
    apply d.congr_deriv
    rw [show G r = cubic p (a p+r*u) (b p+r*v) (C r) by rfl,cubic_d]
    simp only [Pi.pow_apply]
    norm_num
    ring
  have he := h.unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hr')
  rw [ht,zero_mul,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem mean_peak (hz : AnalyticAt ℝ Z 0) (he : Z 0 = 1)
    (hf : ∀ᶠ r in 𝓝 (0:ℝ), let G := cubic p (a p+r*u) (b p+r*v) (C r)
                          G (Z r) = 0 ∧ deriv G (Z r) = 0) :
    deriv Z 0 = -(8/35)*(5*u+3*v) := by
  have hs : ∀ᶠ r in 𝓝 (0:ℝ),
      3/4*(b p+r*v) + 5/4*(a p+r*u)*Z r + 105/64*p*Z r^2 = 0 := by
    filter_upwards [hf] with r h
    have e := h.2
    rwa [cubic_d] at e
  have dx := hz.differentiableAt.hasDerivAt
  have dA := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (a p)).const_mul (5/4)
  have dB := (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add (b p)).const_mul (3/4)
  have d := (dB.add (dA.mul dx)).add ((dx.pow 2).const_mul (105/64*p))
  have e := d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hs)
  norm_num [a,he] at e
  linarith

theorem mean (hc : AnalyticAt ℝ C 0) (hz : AnalyticAt ℝ Z 0) (he : Z 0 = 1)
    (hf : ∀ᶠ r in 𝓝 (0:ℝ), let G := WLead.cubic p (Drift.Compact.a p+r*u)
                              (Drift.Compact.b p+r*v) (C r)
                          G (Z r) = 0 ∧ deriv G (Z r) = 0) :
    deriv (deriv C) 0 = 2/35*(5*u+3*v)^2 := by
  have h₁ := mean_first hc hz hf
  have h₂ := mean_peak hz he hf
  have dx := hz.differentiableAt.hasDerivAt
  have d := ((dx.const_mul (3/4*v)).add ((dx.pow 2).const_mul (5/8*u))).neg
  rw [h₁.deriv_eq]
  refine d.deriv.trans ?_
  rw [he,h₂]
  norm_num
  ring

end Rotor.Joint
end
