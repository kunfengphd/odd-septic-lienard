import JointPositive
import MScaleJet

/-! The weak saddle in the original parameters. The second coordinate
of Arg is unused after pullback. It allows use of the same jet API. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint
open OddOrbit OddRotate DGlobal

def atModel (μ : Model) : Arg := (μ.ε,0,μ.a,μ.b)
def model (μ : Model) (v : Arg) (hv : 0 < v.1) : Model :=
  {μ with ε := v.1, a := v.2.2.1, b := v.2.2.2, positive := hv}

def Signs (C : Arg → ℝ) (v : Arg) :=
  0 < second C v 1 0 ∧ 0 < cross C v ∧ 0 < second C v 0 1 ∧
    det C v < 0 ∧ strength C v < 0

structure PhysicalGraph (μ : Model) (C : Arg → ℝ) : Prop where
  analytic : AnalyticAt ℝ C (atModel μ)
  diagram : ∀ᶠ v in 𝓝 (atModel μ), ∀ h : 0 < v.1, Diagram (vary (model μ v h)) (C v)
  signs : Signs C (atModel μ)

variable {μ : Model} {α p η : ℝ} {B : Arg → ℝ}

theorem Scale.change_model (s : Scale μ α p η) : change α p (atModel μ) = curve (η,p) := by
  simp only [change,atModel,curve,origin,s.coordinateA,s.coordinateB,s.strength]

theorem Window.transfer (w : Window (curve (η,p)) B) (s : Scale μ α p η)
    (hμ : μ.tail = [(3,1)]) (hf : ∃ c, Fold (vary μ) c) :
    PhysicalGraph μ (liftB α p B) ∧
    det (liftB α p B) (atModel μ) = p^2 * det B (curve (η,p)) := by
  have hw := w.positive s hμ hf
  rw [← s.change_model] at w hw
  obtain ⟨ha,h₁,h₂,h₃,h₄,h₅⟩ := conversion s.alpha s.positive w.analytic
  refine ⟨⟨ha,?_,?_⟩,h₄.trans (by rw [s.change_model])⟩
  · have hc : ContinuousAt (change α p) (atModel μ) := by unfold change; fun_prop
    filter_upwards [hc.eventually w.star,
      hc.eventually (w.analytic.continuousAt.eventually (eventually_gt_nhds hw))] with v hs hv
    intro h
    exact chart_diagram h hμ s.alpha s.positive hv hs
  · unfold Signs strength
    rw [h₁,h₂,h₃,h₄,h₅]
    obtain ⟨e₁,e₂,e₃⟩ := w.entries
    have hp := s.positive
    have hα := s.alpha
    exact ⟨mul_pos (mul_pos hα hp) e₁,mul_pos hp e₂,mul_pos (div_pos hp hα) e₃,
      mul_neg_of_pos_of_neg (by positivity) w.saddle,
      mul_neg_of_pos_of_neg (by positivity) w.decrease⟩

theorem weak_saddle :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ μ : Model, μ.tail = [(3,1)] →
      (∃ c, Fold (vary μ) c) → μ.ε * M μ.a μ.b ^ 3 < δ →
      ∃ (C : Arg → ℝ) (α p η : ℝ), PhysicalGraph μ C ∧ Scale μ α p η ∧
        |det C (atModel μ) - p^2*(η^2*leadDet p)| ≤ p^2*(K*η^4) := by
  obtain ⟨δ,hδ,hs⟩ := compact_scale
  obtain ⟨r,K,hr,hK,hw⟩ := uniform_window
  refine ⟨min δ (r/64),K,by positivity,hK,?_⟩
  intro μ hμ hf hh
  obtain ⟨α,p,η,s⟩ := hs μ hμ hf (lt_min_iff.mp hh).1
  have he : η < r := by linarith only [s.small,(lt_min_iff.mp hh).2]
  obtain ⟨B,w,hb⟩ := hw p ⟨s.positive.le,s.below.le⟩ η ⟨s.nonzero,he⟩
  obtain ⟨g,hg⟩ := w.transfer s hμ hf
  refine ⟨_,α,p,η,g,s,?_⟩
  rw [hg,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg p)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg p)

end Rotor.Joint
end
