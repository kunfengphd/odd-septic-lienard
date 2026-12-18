import WLeadBranches
import DoubleUnique
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.WLead

variable {P : Law} {G : ℝ → ℝ → ℝ} {b z : ℝ} {B Z : ℝ → ℝ}

def Mirror (P : Law) : Prop :=
  ∀ t v : ℝ, (P (-t,v)).1 = -(P (t,v)).1 ∧ (P (-t,v)).2 = (P (t,v)).2
def mirror (p : DoubleChart.Args) := ((-p.1.1,p.1.2),p.2)

theorem Center.symmetry (h : Center P G b z) (hp : Mirror P) :
    ∀ᶠ p in 𝓝 ((0,b),z), surface P (mirror p) = surface P p := by
  have ht : ∀ᶠ p : DoubleChart.Args in 𝓝 ((0,b),z), 0 < p.2 :=
    continuousAt_snd.eventually (eventually_gt_nhds h.pos)
  filter_upwards [h.domain_near,ht] with p hd hz
  rcases p with ⟨⟨t,v⟩,u⟩
  obtain ⟨h₁,h₂⟩ := hp t v
  simp only [surface,args,mirror,h₁,h₂]
  exact normal_even hz hd

theorem Center.track_even (h : Center P G b z) (hp : Mirror P) (ht : Track P b z B Z) :
    ∀ᶠ t in 𝓝 (0:ℝ), B (-t) = B t ∧ Z (-t) = Z t := by
  obtain ⟨hb,hz,hb',hz',_,_,eq⟩ := ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.at_zero
  obtain ⟨U,V,hu⟩ := DoubleChart.local_unique h.regular h₁ h₂ h₃ h₄
  let γ := fun t : ℝ => ((t,B t),Z t)
  have hg : Tendsto γ (𝓝 0) (𝓝 ((0,b),z)) := by
    rw [← hb,← hz]
    exact ((continuousAt_id.prodMk hb'.continuousAt).prodMk hz'.continuousAt).tendsto
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0:ℝ))
  have hm : Tendsto (mirror ∘ γ) (𝓝 0) (𝓝 ((0,b),z)) := by
    have hc : Continuous mirror := by unfold mirror; fun_prop
    simpa only [mirror,neg_zero] using (hc.tendsto ((0,b),z)).comp hg
  filter_upwards [hn.eventually eq,eq,(hg.comp hn).eventually hu,hm.eventually hu,
    hg.eventually (h.symmetry hp).eventually_nhds] with t en ep kn kp he
  have hr : (fun u => surface P ((-t,B t),u)) =ᶠ[𝓝 (Z t)]
      fun u => surface P ((t,B t),u) :=
    (show ContinuousAt (fun u => ((t,B t),u)) (Z t) by fun_prop).eventually he
  have e₁ : U (-t) = B (-t) ∧ V (-t) = Z (-t) := kn.mp en
  have e₂ : U (-t) = B t ∧ V (-t) = Z t :=
    kp.mp ⟨he.self_of_nhds.trans ep.1,hr.deriv_eq.trans ep.2⟩
  exact ⟨e₁.1.symm.trans e₂.1,e₁.2.symm.trans e₂.2⟩

theorem even_slope {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) : deriv f 0 = 0 := by
  have d := hf.differentiableAt.hasDerivAt
  have h' : HasDerivAt (fun η => f (-η)) (deriv f 0 * (-1)) 0 :=
    HasDerivAt.comp_of_eq 0 d (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have eq := h'.unique (d.congr_of_eventuallyEq he)
  linarith

end Rotor.WLead
end
