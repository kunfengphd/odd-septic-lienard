import EdgeNineCore
import D3Global

/-! The ninth-degree example follows directly from the general leading-tail
theorem. The two rational rays lie strictly below the cubic ceiling. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Ninth
open OddOrbit DGlobal WLead

variable {ε : ℝ}

theorem kappa_four : kappa 4 = constant := by
  unfold kappa zStar scalePower constant
  rw [lam_one,lam_two,lam_four,Real.sqrt_eq_rpow]
  norm_num

theorem classification (he : 0 < ε) : Classification he := by
  obtain ⟨β,hβ,hdata⟩ := edge_data (n := 4) (d := 1) (coefficients he 0 0 0)
    (by decide) zero_lt_one (by simp [system,tail]) (by simp [system,tail])
  exact from_profile hdata (hβ.trans kappa_four)

theorem two_rays (he : 0 < ε) : ∀ᶠ A in 𝓝[>] (0:ℝ),
    0 < slice 0.36 A ∧ slice 0.36 A < slice 0.37 A ∧ slice 0.37 A < ceiling A ∧
    Active he A 0.36 ∧ Inactive he A 0.37 := by
  obtain ⟨h₁,h₂,h₃⟩ := constant_bounds
  have hp := classification he
  filter_upwards [hp.below _ h₁,hp.above _ h₂,self_mem_nhdsWithin] with A ha hi (hA : 0 < A)
  exact ⟨by unfold slice; positivity,mul_lt_mul_of_pos_right (by norm_num) (by positivity),
    mul_lt_mul_of_pos_right (by linarith) (by positivity),ha,hi⟩

end Rotor.Ninth
end
