import DivideAnalytic
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead

theorem analytic_expansion {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ deriv F 0 = g 0 ∧
      ∀ᶠ x in 𝓝 0, F x = F 0 + x * g x := by
  have ha : AnalyticAt ℝ (fun p : ℝ × ℝ => F p.1) (0,0) :=
    h.comp (f := Prod.fst) (x := ((0,0):ℝ × ℝ)) analyticAt_fst
  obtain ⟨G,hg,he⟩ := Divide.factor ha
  let f := fun x : ℝ => (x,(0:ℝ))
  have hc : ContDiffAt ℝ ω f 0 := by unfold f; fun_prop
  have hd : AnalyticAt ℝ (G ∘ f) 0 := hg.comp (f := f) hc.analyticAt
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), F x = F 0 + x * (G ∘ f) x := by
    filter_upwards [hc.continuousAt.eventually he] with x hx
    exact (sub_eq_iff_eq_add'.mp hx)
  have H := (((hasDerivAt_id' (0:ℝ)).mul hd.differentiableAt.hasDerivAt).const_add (F 0))
    |>.congr_of_eventuallyEq (show F =ᶠ[𝓝 0] fun x => F 0 + x * (G ∘ f) x from hh)
  exact ⟨G ∘ f,hd,by simpa using H.deriv,hh⟩

theorem quadratic_expansion {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (hz : deriv F 0 = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ x in 𝓝 0, F x = F 0 + x^2 * g x := by
  obtain ⟨g,hg,he,hh⟩ := analytic_expansion h
  obtain ⟨r,hr,_,hr'⟩ := analytic_expansion hg
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,hr'] with x hx hy
  rw [hx,hy,← he,hz]
  ring

end Rotor.WLead
end
