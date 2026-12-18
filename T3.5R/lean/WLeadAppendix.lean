import D3Global
import WLeadSmooth

/-! The three degenerating septic charts at fixed positive damping.
The regularity statements concern the global threshold, not an
unspecified local branch. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit OddSharp DGlobal

theorem appendix_B {μ : Model} (hμ : μ.tail = [(3,1)]) :
    (∀ a, Frontier (adjust μ a 0 0) (Bstar μ a)) ∧
    (∀ a, 0 ≤ a → Bstar μ a = 0) ∧
    ContDiffAt ℝ 1 (Bstar μ) 0 ∧ HasDerivAt (Bstar μ) 0 0 ∧
    ¬ DifferentiableAt ℝ (deriv (Bstar μ)) 0 ∧
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[<] (0:ℝ)) (𝓝 (10/21)) ∧
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    (∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ A in 𝓝[>] (0:ℝ), Bstar μ (-A) = A^2*(5/21 + μ.ε^2*A^6*R (μ.ε*A^3))) ∧
    (∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Diagram (OddRotate.vary (adjust μ 0 (-s) 0))
        ((√s)^3*(2/√35 + μ.ε^2*s^3*R (μ.ε*(√s)^3)))) ∧
    (∀ a > 0, ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Diagram (OddRotate.vary (adjust μ a (-s) 0))
        (s^2*(9/40 + s*R s)/a)) := by
  have hm : coeff μ := septic_coeff hμ 0 0 0
  obtain ⟨hf,_,hr⟩ := appendix_D3 (n := 3) (d := 1) hm le_rfl zero_lt_one
    (by simp [hμ]) (by simp [hμ])
  obtain ⟨hl,hu⟩ := threshold_second hμ hf
  refine ⟨hf,fun _ => Bstar_right hm,hr.c1,hr.tangent,hr.no_second,hl,hu,?_,
    second_formula hμ,fun _ => third_formula hμ⟩
  obtain ⟨R,hR,he⟩ := first_formula hμ
  exact ⟨R,hR,he.mono fun A hA => hA.exactDomain.unique (hf (-A)).exactDomain⟩

end Rotor.WLead
end
