import SyncExampleResult

/-! Unmatched first-mode load. An independent disturbance of either sign
is allowed in each mode, with no phase constraint on the first mode. -/
open Set Real MeasureTheory Filter
noncomputable section
namespace Rotor.Sync
open Trap

theorem residual (φ : ℝ) (f : ℝ → ℝ)
    (hm : Measurable f) (hf : ∀ᵐ t, |f t| ≤ 0.0001) :
    ∃ d, Load d ∧ first (3/50) φ d = f := by
  let u : ℝ → ℝ := fun t => 0.015*H (3/50) φ t
  have hu : Continuous u := by unfold u H angle; fun_prop
  refine ⟨fun t => u t + f t, ⟨hu.measurable.add hm, ?_⟩, ?_⟩
  · filter_upwards [hf] with t ht
    refine (abs_add_le _ _).trans ?_
    have he : |u t| = 0.0024 * |cos (angle φ t)| := by
      unfold u H
      rw [show (0.015:ℝ)*(8/3*(3/50)*cos (angle φ t)) =
        0.0024*cos (angle φ t) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.0024)]
    rw [he]
    linarith [Real.abs_cos_le_one (angle φ t)]
  · funext t
    unfold first u
    ring

theorem independent (φ a b c v : ℝ) (f g : ℝ → ℝ)
    (hm : Measurable f) (hf : ∀ᵐ t, |f t| ≤ 0.0001) (hg : Load g) :
    20*(3/50:ℝ) = 1.2 ∧ 0.88 < eccentricity (3/50) ∧ eccentricity (3/50) < 0.89 ∧
    (Calibration a b c 10.954931640625 →
      (Shock v 11 → Outcome (3/50) φ a b c f (second (3/50) φ g) v (fun m => m ≤ 10)) ∧
      (Shock v 12 → Outcome (3/50) φ a b c f (second (3/50) φ g) v
        (fun m => 42 ≤ m ∧ m ≤ 44))) ∧
    (Calibration a b c 12 → 2*π*|v| ∈ Icc 10.95 12.05 →
      Outcome (3/50) φ a b c f (second (3/50) φ g) v (fun m => m ≤ 10)) := by
  obtain ⟨d,hd,rfl⟩ := residual φ f hm hf
  have he : eccentricity (3/50) = (4/5)*eccentricity (3/40) := by
    unfold eccentricity
    ring
  exact ⟨by norm_num, by linarith [micrometres.2.1],
    by linarith [micrometres.2.2],verified (3/50) φ a b c v d g hd hg⟩

end Rotor.Sync
end

#print axioms Rotor.Sync.residual
#print axioms Rotor.Sync.independent
