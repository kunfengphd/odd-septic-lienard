import JointUniform
import MScale

/-! Ruling out the continuation at a nonpositive intercept by the
global B-threshold, including in the shrinking corner near p=1. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint
open OddOrbit OddRotate DGlobal OddSharp

variable {μ : Model} {α p η : ℝ} {B : Arg → ℝ}

theorem Window.positive (w : Window (curve (η,p)) B) (s : Scale μ α p η)
    (hμ : μ.tail = [(3,1)]) (hf : ∃ C, Fold (vary μ) C) : 0 < B (curve (η,p)) := by
  rcases w.test with h|⟨b,⟨hb,hle⟩,z,hz⟩
  · exact h
  change b ≤ Drift.Compact.b p at hle
  change WLead.Stationary p η (Drift.Compact.a p) b 0 z at hz
  rw [← s.coordinateA] at hz
  have hh := physical hμ s.alpha s.positive s.strength hz
  rw [mul_zero,zero_div] at hh
  have hp := s.positive
  have hα := s.alpha
  have hr : 0 < α^2*b/p := by positivity
  have hs : α^2*b/p ≤ μ.b := by
    rw [← s.coordinateB] at hle
    calc
      _ ≤ α^2*(p*μ.b/α^2)/p := by gcongr
      _ = _ := by field_simp
  have hm : coeff μ := WLead.septic_coeff hμ 0 0 0
  have hk := WLead.Bstar_spec hm μ.a
  have hu := (hk.exactDomain μ.b).mp hf
  have hn : μ.a < 0 := lt_of_not_ge fun ha =>
    (hr.trans_le hs).not_ge (hu.le.trans_eq (hk.nonnegative ha))
  have hi := WLead.identify hm hn hr hh
  exact (hu.not_ge (hi.le.trans hs)).elim

theorem chart_diagram {v : Arg} {c : ℝ} (hv : 0 < v.1) (hμ : μ.tail = [(3,1)])
    (hα : 0 < α) (hp : 0 < p) (hc : 0 < c)
    (hs : ∃ z, WLead.Stationary p (v.1*α^3/p) (p*v.2.2.1/α) (p*v.2.2.2/α^2) (c) z) :
    let ν : Model := {μ with ε := v.1, a := v.2.2.1, b := v.2.2.2, positive := hv}
    Diagram (vary ν) (α^3/p * c) := by
  intro ν
  obtain ⟨z,hz⟩ := hs
  have hm : coeff ν := WLead.septic_coeff (μ := ν) hμ 0 0 0
  apply hm.cSweep.diagram
  refine ⟨by positivity,α*z/2,?_⟩
  have hh := physical (μ := ν) hμ hα hp rfl hz
  rw [show α^2*(p*v.2.2.2/α^2)/p = v.2.2.2 by field_simp,
    show α^3*c/p = α^3/p * c by ring] at hh
  exact hh

end Rotor.Joint
end
