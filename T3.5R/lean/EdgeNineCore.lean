import EdgeNineLaw
import D3Threshold

/-! The global threshold on the ninth-degree tail. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Ninth
open DGlobal OddOrbit WLead

variable {ε A : ℝ} {he : 0 < ε} {f : ℝ → ℝ}

def threshold (he : 0 < ε) := Bstar (system he 0 0 0)

theorem threshold_spec (he : 0 < ε) (a : ℝ) :
    Frontier (system he a 0 0) (threshold he a) :=
  Bstar_spec (coefficients he 0 0 0) a

theorem threshold_bound (he : 0 < ε) (hA : 0 < A) :
    0 < threshold he (-A) ∧ threshold he (-A) < 2/(3*Real.sqrt 3)*A^((3:ℝ)/2) :=
  frontier_bound he hA (threshold_spec he (-A))

theorem constant_bounds : 0.36 < constant ∧ constant < 0.37 ∧
    0.38 < 2/(3*Real.sqrt 3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 80/189)
  have hp := Real.sqrt_nonneg ((80:ℝ)/189)
  have h₁ : 0.648 < Real.sqrt (80/189) := by nlinarith
  have h₂ : Real.sqrt (80/189) < 0.666 := by nlinarith
  refine ⟨by unfold constant; linarith,by unfold constant; linarith,?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have h₃ : Real.sqrt 3 < 1.75 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith

structure Classification (he : 0 < ε) : Prop where
  bound : ∀ A > 0, 0 < threshold he (-A) ∧
    threshold he (-A) < 2/(3*Real.sqrt 3)*A^((3:ℝ)/2)
  asymptotic : Tendsto (fun A => threshold he (-A)/A^((3:ℝ)/2))
    (𝓝[>] (0:ℝ)) (𝓝 constant)
  tangent_limit : Tendsto (fun A => deriv (threshold he) (-A)/Real.sqrt A)
    (𝓝[>] (0:ℝ)) (𝓝 (-(3/2)*constant))
  regularity : Edge.Regularity 2 1 constant (threshold he)
  below : ∀ γ < constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Active he A γ
  above : ∀ γ > constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Inactive he A γ

theorem from_profile (h : Edge.Data 2 1 f (threshold he)) (h₀ : f 0 = constant) :
    Classification he := by
  have hv := value_limit h
  have hd := derivative_limit h
  have hr := h.regularity
  rw [h₀] at hv hd hr
  obtain ⟨h₁,h₂⟩ := ray_classification he (Eventually.of_forall fun A => threshold_spec he (-A)) hv
  exact ⟨fun _ hA => threshold_bound he hA,hv,hd,hr,h₁,h₂⟩

end Rotor.Ninth
end
