import MCorrectionCompact
import WLeadTilt

/-! Quadratic shift along the null direction of the averaged Hessian.
The formula is regular at p=0. The determinant identity is algebraic and
displays explicitly which three higher-order remainders must be bounded. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.Drift.Tilt
open WLead

theorem fixedC (p u : ℝ) (h : u < 1) :
    Tendsto (fun η => surface (lawC p u) ((η,c p u),1)/η^2) (𝓝[≠] 0) (𝓝 (-C p u)) :=
  law_limit (D := ⟨p,a p u,b p u,c p u⟩) rfl (law p u h)

theorem shiftC (p u : ℝ) (h : u < 1) {B Z : ℝ → ℝ}
    (hb : B 0 = c p u) (hz : Z 0 = 1) (hB : AnalyticAt ℝ B 0) (hZ : AnalyticAt ℝ Z 0)
    (he : ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η)
    (hf : ∀ᶠ η in 𝓝 (0:ℝ), normalized (η,p,a p u,b p u,B η,Z η) = 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B η = c p u + C p u * η^2 + η^4 * R η := by
  have hs := centerC p u h
  obtain ⟨_,hd,_,hn⟩ := hs.at_zero
  obtain ⟨R,hr,eq⟩ := Correction.shift hs.regular hd hn hb hz hB hZ he hf (fixedC p u h)
  rw [neg_neg,slopeC,div_one] at eq
  exact ⟨R,hr,eq⟩

theorem exactC (p u : ℝ) (h : u < 1) {B Z : ℝ → ℝ}
    (ht : Track (lawC p u) (c p u) 1 B Z) :
    ∃ R, Expansion (lawC p u) (c p u) (C p u) B Z R := by
  have he := (centerC p u h).track_even (fun _ _ => ⟨rfl,rfl⟩) ht
  exact expansion (centerC p u h) ht he (fixedC p u h) (by rw [slopeC,div_one])

theorem correctedC (p u : ℝ) (h : u < 1) :
    ∃ B Z R : ℝ → ℝ, Expansion (lawC p u) (c p u) (C p u) B Z R := by
  obtain ⟨B,Z,hB,_⟩ := branchC p u h
  obtain ⟨R,hR⟩ := exactC p u h hB
  exact ⟨B,Z,R,hR⟩

theorem negative_second {p : ℝ} (hp : p ≤ 1) :
    deriv (deriv (C p)) 0 ≤ -(343/301989888)*950 := by
  rw [C_second]
  linarith

theorem det_coefficient (p : ℝ) :
    (64/49) * (18/35) * deriv (deriv (C p)) 0 = (2050*p-3000)/1310720 := by
  rw [C_second]
  ring

theorem det_negative {p : ℝ} (hp : p ≤ 1) :
    (2050*p-3000)/1310720 ≤ -(950/1310720) := by linarith

theorem det_expansion (p η R S T : ℝ) :
    (64/49)*((η^2*deriv (deriv (C p)) 0 + η^4*R)*(18/35 + η^2*T) - (η^2*S)^2) =
    η^2*((2050*p-3000)/1310720 + η^2*(64/49)*
      (deriv (deriv (C p)) 0*T + (18/35)*R - S^2 + η^2*R*T)) := by
  rw [← det_coefficient]
  ring

end Rotor.Drift.Tilt
end
