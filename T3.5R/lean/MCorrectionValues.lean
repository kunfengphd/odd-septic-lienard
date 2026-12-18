import MCorrectionTrack
import DriftLimit

/-! The septic fold, the edge of the positive-fold domain, and the
quintic degeneration. Each coefficient comes from the actual orbit,
through the signed drift of the two axis flights. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.Drift
open WLead

theorem law_limit {D : Shape} {C : ℝ} {F : ℝ → ℝ}
    (hd : D.force = F) (h : ∃ P Q S p q s, Law F C P Q S p q s) :
    Tendsto (fun η => normalized (η,D.w,D.a,D.b,D.c,1)/η^2)
      (𝓝[≠] 0) (𝓝 (-C)) := by
  rw [← hd] at h
  obtain ⟨P,Q,S,p,q,s,hh⟩ := h
  exact hh.limit

namespace Seventh

theorem fixedC (t : ℝ) :
    Tendsto (fun η => surface (lawC t) ((η,c t),1)/η^2) (𝓝[≠] 0) (𝓝 (-C t)) := by
  apply law_limit (D := ⟨1,a t,b t,c t⟩) _ (law t)
  funext x
  simp [Shape.force,F]

theorem coefficient_negative {t : ℝ} (ht : t ≤ 0) : C t ≤ -(343/301989888)*41 := by
  have h₁ := sq_nonneg t
  have h₂ : t^3 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos h₁ ht
  unfold C
  linarith

theorem correctedC (t : ℝ) (ht : t ≤ 0) :
    ∃ B Z R : ℝ → ℝ, Expansion (lawC t) (c t) (C t) B Z R ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), deriv B η < 0 ∧ B η < c t := by
  obtain ⟨B,Z,hB,he⟩ := branchC t ht
  obtain ⟨R,hR⟩ := expansion (centerC t ht) hB he (fixedC t) (k := C t)
    (by rw [slopeC,div_one])
  exact ⟨B,Z,R,hR,hR.negative ((coefficient_negative ht).trans_lt (by norm_num))⟩

theorem fixedB :
    Tendsto (fun η => surface lawB ((η,b 0),1)/η^2) (𝓝[≠] 0) (𝓝 (-C 0)) := by
  have h := fixedC 0
  simpa only [surface,args,lawB,lawC,c,mul_zero,zero_div] using h

theorem correctedB :
    ∃ B Z R : ℝ → ℝ, Expansion lawB (35/48) (-(164/3)*(343/301989888)) B Z R ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), deriv B η < 0 ∧ B η < 35/48 := by
  obtain ⟨B,Z,hB,he⟩ := branchB
  obtain ⟨R,hR⟩ := expansion centerB hB he fixedB
    (k := -(164/3)*(343/301989888)) (by rw [slopeB,correctionB])
  rw [show b 0 = 35/48 by norm_num [b]] at hR
  exact ⟨B,Z,R,hR,hR.negative (by norm_num)⟩

end Seventh

namespace Fifth

theorem fixedC :
    Tendsto (fun η => surface lawC ((η,5/8),1)/η^2) (𝓝[≠] 0) (𝓝 (-C)) := by
  apply law_limit (D := ⟨0,1,-5/3,5/8⟩) _ law
  funext x
  unfold Shape.force F
  dsimp
  ring

theorem correctedC :
    ∃ B Z R : ℝ → ℝ, Expansion lawC (5/8) (-125/147456) B Z R ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), deriv B η < 0 ∧ B η < 5/8 := by
  obtain ⟨B,Z,hB,he⟩ := branchC
  obtain ⟨R,hR⟩ := expansion centerC hB he fixedC (k := C) (by rw [slopeC,div_one])
  exact ⟨B,Z,R,hR,hR.negative (by norm_num [C])⟩

end Fifth

end Rotor.Drift
end
