import WLeadAsymptotics

/-! The one-sided limits of the second derivative of the threshold. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit OddSharp

theorem quadratic_second {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    deriv (deriv (fun x => x^2*f x)) 0 = 2 * f 0 := by
  have he : deriv (fun x => x^2*f x) =ᶠ[𝓝 (0:ℝ)]
      (fun x => 2*x*f x + x^2*deriv f x) := by
    filter_upwards [h.eventually_analyticAt] with x hx
    have d := ((hasDerivAt_id' x).pow 2).mul hx.differentiableAt.hasDerivAt
    simpa using! d.deriv
  have d := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul h.differentiableAt.hasDerivAt).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul h.deriv.differentiableAt.hasDerivAt)
  rw [he.deriv_eq]
  simpa using! d.deriv

theorem second_agree {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : F =ᶠ[𝓝[s] 0] G) (hg : AnalyticAt ℝ G 0) :
    Tendsto (deriv (deriv F)) (𝓝[s] 0) (𝓝 (deriv (deriv G) 0)) := by
  have hh := eventually_nhdsWithin_iff.mp h
  refine (hg.deriv.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hh.eventually_nhds,self_mem_nhdsWithin] with t ht hm
  have he : F =ᶠ[𝓝 t] G := by
    filter_upwards [ht,hs.mem_nhds hm] with x hx hxs using hx hxs
  exact he.deriv.deriv_eq.symm

theorem threshold_second {μ : Model} {B : ℝ → ℝ} (hμ : μ.tail = [(3,1)])
    (hB : ∀ a, DGlobal.Frontier (adjust μ a 0 0) (B a)) :
    Tendsto (deriv (deriv B)) (𝓝[<] (0:ℝ)) (𝓝 (10/21)) ∧
    Tendsto (deriv (deriv B)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨R,hR,hf⟩ := first_formula hμ
  constructor
  · let g := fun a : ℝ => μ.ε*(-a)^3
    let f := fun a : ℝ => 5/21 + μ.ε^2*(-a)^6 * R (g a)
    have hg : ContDiffAt ℝ ω g 0 := by unfold g; fun_prop
    have hr : ContDiffAt ℝ ω (R ∘ g) 0 :=
      ContDiffAt.comp (f := g) (g := R) _ (by simp [g]; exact hR.contDiffAt) hg
    have ha : AnalyticAt ℝ f 0 :=
      analyticAt_const.add ((show ContDiffAt ℝ ω (fun a : ℝ => μ.ε^2*(-a)^6) 0 by fun_prop).analyticAt.mul hr.analyticAt)
    have he : B =ᶠ[𝓝[<] 0] (fun a => a^2 * f a) := by
      have hn : Tendsto (fun a : ℝ => -a) (𝓝[<] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have ht : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
          exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with a (ha : a < 0) using neg_pos.mpr ha
      filter_upwards [hn.eventually hf] with a hx
      rw [neg_neg,neg_sq] at hx
      exact hx.exactDomain.unique (hB a).exactDomain
    have hc : AnalyticAt ℝ (fun a => a^2 * f a) 0 :=
      (analyticAt_id.pow 2).mul ha
    have hh := second_agree isOpen_Iio he hc
    rw [quadratic_second ha] at hh
    norm_num [f] at hh
    exact hh
  · have he : B =ᶠ[𝓝[>] 0] (fun _ => (0:ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      exact (hB a).nonnegative ha.le
    simpa using second_agree isOpen_Ioi he analyticAt_const

end Rotor.WLead
end
