import EdgeOptimal

/-! Edge regularity in the independent variable a. The point at which
regularity is tested is the join a=0. -/
open Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace Rotor.Edge

structure Regularity (k : ℕ) (d κ : ℝ) (B : ℝ → ℝ) : Prop where
  value : (fun ρ => B (-(d*ρ^k)) - d*ρ^(k+1)*κ)
    =O[𝓝[>] (0:ℝ)] (fun ρ => ρ^(k+2))
  derivative : (fun ρ => deriv B (-(d*ρ^k)) + ((k:ℝ)+1)/(k:ℝ)*κ*ρ)
    =O[𝓝[>] (0:ℝ)] (fun ρ => ρ^2)
  c1 : ContDiffAt ℝ 1 B 0
  zero : B 0 = 0
  tangent : HasDerivAt B 0 0
  holder : LocalHolder (deriv B) ((k:ℝ)⁻¹)
  sharp : ∀ γ : ℝ, (k:ℝ)⁻¹ < γ → ¬ LocalHolder (deriv B) γ
  no_second : ¬ DifferentiableAt ℝ (deriv B) 0

theorem Data.regularity {k : ℕ} {d : ℝ} {f B : ℝ → ℝ} (h : Data k d f B) :
    Regularity k d (f 0) B :=
  ⟨h.value_expansion,h.expansion,h.contDiff,h.zero,h.deriv_zero,h.holder,
    fun _ hγ => h.optimal hγ,h.no_second⟩

end Rotor.Edge
end
