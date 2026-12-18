import WLeadLimit

open Set Real intervalIntegral
noncomputable section
namespace Rotor.WLead
open VarFlow

theorem energy_lead_abc (l : Tail) (n : ℕ) (hl : ∀ x, high l 0 x = x^(2*n+1))
    (a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun η => energy l ((0,η,a,b,c),z/2))
      ((lam n * z^n + a * lam 2 * z^2 + b * lam 1 * z + c) * (π*z/2)) 0 := by
  let U (j : ℕ) (t : ℝ) := wave z t ^ 2 * wave z t ^ (2*j)
  have hu (j : ℕ) : Continuous (U j) := by unfold U wave; fun_prop
  have hm (j : ℕ) : (∫ t in -(π/2)..π/2, U j t) = π/2 * z * lam j * z^j := by
    unfold U wave
    rw [harmonic_moment j,Real.sq_sqrt hz.le]
  have e (t : ℝ) : powerLoss l (0,0,a,b,c) (wave z t) =
      U n t + a * U 2 t + b * U 1 t + c * U 0 t := by
    simp only [powerLoss,hl,U]
    rw [pow_succ]
    ring
  have he : (∫ t in -(π/2)..π/2, powerLoss l (0,0,a,b,c) (wave z t)) =
      (lam n * z^n + a * lam 2 * z^2 + b * lam 1 * z + c) * (π*z/2) := by
    simp only [e]
    rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
      integral_const_mul,hm,hm,hm,hm,lam_zero]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [← he]
  exact energy_derivative l 0 a b c hz

end Rotor.WLead
end
