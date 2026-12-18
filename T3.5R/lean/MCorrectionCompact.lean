import MCorrectionValues
import WLeadCompact

/-! The compact parameter includes the quintic endpoint p=0.
The bound on the coefficient is uniform in p. The analytic germ in this
statement is constructed for each p separately. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.Drift.Compact
open WLead

theorem fixedC (p : ℝ) :
    Tendsto (fun η => surface (lawC p) ((η,c p),1)/η^2) (𝓝[≠] 0) (𝓝 (-C p)) :=
  law_limit (D := ⟨p,a p,b p,c p⟩) rfl (law p)

theorem exactC (p : ℝ) {B Z : ℝ → ℝ} (h : Track (lawC p) (c p) 1 B Z) :
    ∃ R, Expansion (lawC p) (c p) (C p) B Z R := by
  have he := (centerC p).track_even (fun _ _ => ⟨rfl,rfl⟩) h
  exact expansion (centerC p) h he (fixedC p) (by rw [slopeC,div_one])

theorem correctedC (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ B Z R : ℝ → ℝ, Expansion (lawC p) (c p) (C p) B Z R ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), deriv B η < 0 ∧ B η < c p := by
  obtain ⟨B,Z,hB,_⟩ := branchC p
  obtain ⟨R,hR⟩ := exactC p hB
  exact ⟨B,Z,R,hR,hR.negative ((negative hp).trans_lt (by norm_num))⟩

end Rotor.Drift.Compact
end
