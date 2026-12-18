import TurnFamily

/-! The physical turning-layer lemma (Section 16), including the
independence of L from the limiting curvature, the physical interval,
the coefficient family, and the entrance value. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {δ m M K D κ E L : ℝ} {X g : ℝ → ℝ → ℝ}

def remainder (X g : ℝ → ℝ → ℝ) (δ E : ℝ) :=
  X E δ - E*(∫ x in 0..δ, g E x)

theorem Profile.identity (h : Profile X g δ m M K D κ) (hE : 0 < E) :
    E^((1:ℝ)/3) * remainder X g δ E =
    h.family.value E * κ^(-(1:ℝ)/3) := by
  have hκ := h.bend
  have hp := sq_pos_of_pos (scale_pos hκ hE)
  have hs : scale κ E * κ^(-(1:ℝ)/3) = E^((1:ℝ)/3) := by
    rw [neg_div,Real.rpow_neg hκ.le,one_div,scale,Real.mul_rpow hκ.le hE.le]
    have hn := Real.rpow_pos_of_pos hκ ((3:ℝ)⁻¹)
    field_simp
  change E^((1:ℝ)/3) * remainder X g δ E =
    (variableX (scale κ E) (X E) (δ*scale κ E ^ 2) -
      variableP (scale κ E) E (g E) (δ*scale κ E ^ 2)) * κ^(-(1:ℝ)/3)
  rw [variableX,variableP,mul_div_cancel_right₀ _ hp.ne',← hs,remainder]
  ring

theorem Profile.limit (h : Profile X g δ m M K D κ)
    (u : ∀ F : Family, Tendsto F.value atTop (𝓝 L)) :
    Tendsto (fun E => E^((1:ℝ)/3)*remainder X g δ E) atTop (𝓝 (L*κ^(-(1:ℝ)/3))) := by
  apply ((u h.family).mul_const _).congr'
  filter_upwards [eventually_gt_atTop 0] with E hE using (h.identity hE).symm

theorem local_lemma : ∃ L > 0, ∀ (X g : ℝ → ℝ → ℝ) (δ m M K D κ : ℝ),
    Profile X g δ m M K D κ →
    Tendsto (fun E => E^((1:ℝ)/3)*(X E δ - E*(∫ x in 0..δ, g E x))) atTop
      (𝓝 (L*κ^(-(1:ℝ)/3))) := by
  obtain ⟨L,hL,u⟩ := universal
  exact ⟨L,hL,fun _ _ _ _ _ _ _ _ h => h.limit u⟩

end Rotor.Turn
end
