import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter intervalIntegral
open scoped Topology
noncomputable section
namespace Rotor.WLead

variable {D : Type*} [MetricSpace D]
theorem parametric_unit {f : D → ℝ → ℝ} {p : D}
    (h : ∀ u ∈ Icc (0:ℝ) 1, ContinuousAt (fun q : D × ℝ => f q.1 q.2) (p,u))
    (hi : ∀ᶠ q in 𝓝 p, IntervalIntegrable (f q) MeasureTheory.volume 0 1) :
    ContinuousAt (fun q => ∫ t in (0:ℝ)..1, f q t) p := by
  apply Metric.continuousAt_iff.mpr
  intro ε he
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1, ‖f q u - f p u‖ < ε/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hs : ContinuousAt (fun q : D × ℝ => f q.1 q.2 - f p q.2) (p,u) :=
      (h u hu).sub ((h u hu).comp (x := (p,u)) (f := fun q : D × ℝ => (p,q.2))
        (continuousAt_const.prodMk continuousAt_snd))
    exact hs.norm.eventually (eventually_lt_nhds (by simpa using half_pos he))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (h₁.and hi)
  refine ⟨δ,hδ,?_⟩
  intro q hq
  obtain ⟨hu,hq'⟩ := hδ' (Metric.mem_ball.mpr hq)
  rw [dist_eq_norm,← integral_sub hq' hi.self_of_nhds]
  have H : ‖∫ u in (0:ℝ)..1, f q u - f p u‖ ≤ ε/2 * |(1:ℝ)-0| := by
    apply norm_integral_le_of_norm_le_const
    intro u h
    exact (hu u (by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc h)).le
  exact lt_of_le_of_lt H (by simpa using half_lt_self he)
end Rotor.WLead
end
