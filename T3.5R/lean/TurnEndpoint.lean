import TurnPassage
import TurnTheorem

/-! A single branch expansion through the turning layer up to the
axis, with varying drift, entrance, and exit points. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {δ m M A D q κ R L : ℝ} {a b : ℝ → ℝ} {X g P : ℝ → ℝ → ℝ}

structure Transit (X g P : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (δ m M A D q κ R : ℝ) : Prop where
  span : 0 < δ
  low : 0 < m
  entrance : 0 ≤ A
  second : 0 ≤ D
  braking : 0 < q
  bend : 0 < κ
  run : ∀ᶠ E in atTop, Passage (X E) (g E) (P E) (a E) (b E) δ m M A D q E ∧ b E ≤ R
  curvature : Tendsto (fun E => deriv (g E) 0) atTop (𝓝 κ)

namespace Transit

variable (h : Transit X g P a b δ m M A D q κ R)
include h

theorem profile : Profile X g δ m M (2/q) D κ := by
  refine ⟨h.span,h.low,h.second,h.bend,?_,h.curvature⟩
  filter_upwards [h.run,eventually_gt_atTop 0,eventually_ge_atTop (2*A/q)] with E hr hE he
  exact hr.1.prepare h.span h.braking hE h.entrance ((div_le_iff₀ h.braking).mp he)

theorem error :
    Tendsto (fun E => E^((1:ℝ)/3)*((X E (b E) - E*P E (b E)) - remainder X g δ E))
      atTop (𝓝 0) := by
  let d := m*δ^2/2
  have hm := h.low
  have hδ := h.span
  have hd : 0 < d := by unfold d; positivity
  have hu : Tendsto (fun E : ℝ => E^(-((2:ℝ)/3))*(R/d)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).mul_const (R/d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [h.run,eventually_gt_atTop 0] with E hr hE
    obtain ⟨p,_⟩ := hr
    rw [remainder,p.primitive_eq hδ]
    exact mul_nonneg (by positivity) ((p.exit hδ).bound hE hd (p.exit_lower hδ hE)).1
  filter_upwards [h.run,eventually_gt_atTop 0] with E hr hE
  obtain ⟨p,hR⟩ := hr
  rw [remainder,p.primitive_eq hδ]
  have hh := ((p.exit hδ).bound hE hd (p.exit_lower hδ hE)).2
  have ht := hh.trans (div_le_div_of_nonneg_right
    (show b E-δ ≤ R by linarith) (mul_pos hd hE).le)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E^((1:ℝ)/3))).trans_eq
  rw [show -((2:ℝ)/3) = (1:ℝ)/3 - 1 by norm_num,Real.rpow_sub_one hE.ne']
  ring

theorem expansion (u : ∀ F : Family, Tendsto F.value atTop (𝓝 L)) :
    Tendsto (fun E => E^((1:ℝ)/3)*(X E (b E)-E*P E (b E))) atTop (𝓝 (L*κ^(-(1:ℝ)/3))) := by
  have hh := (h.profile.limit u).add h.error
  rw [add_zero] at hh
  apply hh.congr
  intro E
  ring

end Transit

theorem endpoint : ∃ L > 0, ∀ (X g P : ℝ → ℝ → ℝ) (a b : ℝ → ℝ)
    (δ m M A D q κ R : ℝ), Transit X g P a b δ m M A D q κ R →
    Tendsto (fun E => E^((1:ℝ)/3)*(X E (b E)-E*P E (b E))) atTop (𝓝 (L*κ^(-(1:ℝ)/3))) := by
  obtain ⟨L,hL,u⟩ := universal
  exact ⟨L,hL,fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.expansion u⟩

end Rotor.Turn
end
