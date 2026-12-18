import SyncExample
import JoinVerified

/-! Direct application of the certified mechanical theorem, including
the full intermediate impulse band at calibration B. -/
open Set Real
noncomputable section
namespace Rotor.Sync
open Trap

/-- The exact change of variables does not restrict amplitude or phase.
Only f and g, the two additive residuals, are restricted by Load. -/
theorem verified (A φ a b c v : ℝ) (f g : ℝ → ℝ) (hf : Load f) (hg : Load g) :
    (Calibration a b c 10.954931640625 →
      (Shock v 11 → Outcome A φ a b c (first A φ f) (second A φ g) v (fun m => m ≤ 10)) ∧
      (Shock v 12 → Outcome A φ a b c (first A φ f) (second A φ g) v
        (fun m => 42 ≤ m ∧ m ≤ 44))) ∧
    (Calibration a b c 12 → 2*π*|v| ∈ Icc 10.95 12.05 →
      Outcome A φ a b c (first A φ f) (second A φ g) v (fun m => m ≤ 10)) := by
  obtain ⟨ha,hb⟩ := Rotor.Join.verified a b c f g v hf hg
  exact ⟨fun ca => ⟨fun u => transfer A φ hf hg ((ha ca).1 u),
    fun u => transfer A φ hf hg ((ha ca).2 u)⟩,
    fun cb u => transfer A φ hf hg (hb cb u)⟩

/-- At the 1.5 µm synchronous amplitude, the projected second-mode
eccentricity is between 1.10 and 1.11 µm. Every listed outcome includes
global existence, uniqueness and every post-transient 150 ms window. -/
theorem example_8000 (φ a b c v : ℝ) (f g : ℝ → ℝ) (hf : Load f) (hg : Load g) :
    20*(3/40:ℝ) = 1.5 ∧ 1.10 < eccentricity (3/40) ∧ eccentricity (3/40) < 1.11 ∧
    (Calibration a b c 10.954931640625 →
      (Shock v 11 → Outcome (3/40) φ a b c (first (3/40) φ f) (second (3/40) φ g) v
        (fun m => m ≤ 10)) ∧
      (Shock v 12 → Outcome (3/40) φ a b c (first (3/40) φ f) (second (3/40) φ g) v
        (fun m => 42 ≤ m ∧ m ≤ 44))) ∧
    (Calibration a b c 12 → 2*π*|v| ∈ Icc 10.95 12.05 →
      Outcome (3/40) φ a b c (first (3/40) φ f) (second (3/40) φ g) v
        (fun m => m ≤ 10)) :=
  ⟨micrometres.1,micrometres.2.1,micrometres.2.2,verified (3/40) φ a b c v f g hf hg⟩

end Rotor.Sync
end
