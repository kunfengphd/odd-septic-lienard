import DivideAnalytic
import WLeadEven

/-! Even analytic expansions with all other parameters left free. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : ℝ × P → ℝ} {x : P}

def reflect (p : ℝ × P) := (-p.1,p.2)

theorem even_term (hf : AnalyticAt ℝ f (0,x))
    (he : ∀ᶠ y in 𝓝 ((0,x) : ℝ × P), f (reflect y) = f y) :
    ∃ g : ℝ × P → ℝ, AnalyticAt ℝ g (0,x) ∧
      (∀ᶠ y in 𝓝 ((0,x) : ℝ × P), g (reflect y) = g y) ∧
      (∀ᶠ y in 𝓝 ((0,x) : ℝ × P), f y = f (0,y.2) + y.1^2 * g y) := by
  obtain ⟨a,ha,ea⟩ := Divide.factor hf
  obtain ⟨g,hg,eg⟩ := Divide.factor ha
  have hr : Tendsto (reflect (P := P)) (𝓝 (0,x)) (𝓝 (0,x)) := by
    have hc : Continuous (reflect (P := P)) := by unfold reflect; fun_prop
    simpa [reflect] using hc.tendsto (0,x)
  have hzero : ∀ᶠ v in 𝓝 x, a (0,v) = 0 := by
    have ht : ContinuousAt (fun v => ((0,v) : ℝ × P)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually he.eventually_nhds,ht.eventually ea.eventually_nhds,
      ht.eventually hf.eventually_analyticAt,ht.eventually ha.eventually_analyticAt] with v hv hx hu hw
    have hc : AnalyticAt ℝ (fun t : ℝ => (t,v)) 0 := analyticAt_id.prod analyticAt_const
    have hs := WLead.even_slope (hu.comp (f := fun t : ℝ => (t,v)) hc)
      (hc.continuousAt.eventually hv)
    have hh : (fun t => f (t,v) - f (0,v)) =ᶠ[𝓝 (0:ℝ)] fun t => t*a (t,v) :=
      hc.continuousAt.eventually hx
    have df := (hu.comp (f := fun t : ℝ => (t,v)) hc).differentiableAt.hasDerivAt
    have da := (hw.comp (f := fun t : ℝ => (t,v)) hc).differentiableAt.hasDerivAt
    have hp := ((hasDerivAt_id' (0:ℝ)).mul da).congr_of_eventuallyEq hh
    have he' := hp.unique (df.sub_const (f (0,v)))
    simpa [hs] using he'
  have hq : ∀ᶠ y in 𝓝 ((0,x) : ℝ × P), f y = f (0,y.2) + y.1^2*g y := by
    filter_upwards [continuousAt_snd.eventually hzero,ea,eg] with y hy h₁ h₂
    rw [hy,sub_zero] at h₂
    rw [h₂] at h₁
    rw [sq,mul_assoc,← h₁]
    ring
  refine ⟨g,hg,?_,hq⟩
  filter_upwards [he,hr.eventually hq,hq] with y hy ht hs
  rcases y with ⟨r,v⟩
  by_cases hr' : r = 0
  · simp [reflect,hr']
  rw [ht,hs] at hy
  simp only [reflect,neg_sq,add_right_inj] at hy
  exact mul_left_cancel₀ (pow_ne_zero _ hr') hy

theorem fourth (hf : AnalyticAt ℝ f (0,x))
    (he : ∀ᶠ y in 𝓝 ((0,x) : ℝ × P), f (reflect y) = f y) :
    ∃ (A : P → ℝ) (R : ℝ × P → ℝ), AnalyticAt ℝ A x ∧ AnalyticAt ℝ R (0,x) ∧
      ∀ᶠ y in 𝓝 ((0,x) : ℝ × P), f y = f (0,y.2) + y.1^2*A y.2 + y.1^4*R y := by
  obtain ⟨g,hg,eg,hq⟩ := even_term hf he
  obtain ⟨R,hR,_,hr⟩ := even_term hg eg
  refine ⟨fun v => g (0,v),R,hg.comp (f := fun v => ((0,v) : ℝ × P))
    (analyticAt_const.prod analyticAt_id),hR,?_⟩
  filter_upwards [hq,hr] with y hy hz
  rw [hy,hz]
  ring

end Rotor.Joint
end
