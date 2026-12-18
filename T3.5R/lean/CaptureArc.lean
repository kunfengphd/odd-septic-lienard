import CapturePlane
import CertEvents

/-! Existence for every summary, including empty integration grids. -/
noncomputable section
namespace Rotor.Cert
open Rotor.Enclosure

theorem model_global (m : Model) (x₀ v₀ : ℝ) :
    ∃ x v : ℝ → ℝ, x 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t ≥ 0, Arc x v m.accel t := by
  unfold Model.accel
  apply Rotor.Trap.corner_global _ _ x₀ v₀
  · cases m <;> constructor <;> norm_num [Model.sign] <;> split <;> norm_num
  · cases m <;> norm_num [Model.sign]

theorem reference_exists (s : Summary) :
    ∃ x v : ℝ → ℝ, Arc x v s.m.accel (cut s.count) ∧
      x 0 = (s.src.natAbs : ℝ)/E8 ∧ v 0 = 0 := by
  obtain ⟨x,v,hx,hv,h⟩ := model_global s.m ((s.src.natAbs : ℝ)/E8) 0
  exact ⟨x,v,h _ (cut_nonneg _),hx,hv⟩

theorem reference_exists_decimal (s : Summary) :
    ∃ x v : ℝ → ℝ, Arc x v s.m.accel (cut s.count) ∧
      x 0 = (s.src.natAbs : ℝ)/100000000 ∧ v 0 = 0 := by
  simpa [E8] using reference_exists s

end Rotor.Cert
end
