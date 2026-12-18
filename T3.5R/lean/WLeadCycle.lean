import WLeadLam

/-! The full-period coefficient in the velocity formulation is the
same coefficient that appears in the half-orbit energy calculation. -/
open Real intervalIntegral
noncomputable section
namespace Rotor.WLead

theorem cos_cycle (j : ℕ) :
    (∫ t in 0..2*π, cos t ^ (2*j)) = 2*π * (Nat.centralBinom j : ℝ) / 4^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ((j:ℝ)+1) * (Nat.centralBinom (j+1) : ℝ) =
        2 * (2 * (j:ℝ)+1) * (Nat.centralBinom j : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    rw [Nat.mul_succ,integral_cos_pow,ih,Real.sin_zero,Real.sin_two_pi,pow_succ (4:ℝ) j]
    push_cast
    have h' : 0 < 2 * (j:ℝ) + 2 := by positivity
    field_simp
    linarith [congrArg (fun v : ℝ => π * v) h]

theorem lam_cycle (j : ℕ) :
    (2*(j:ℝ)+1)/π * (∫ t in 0..2*π, cos t ^ (2*j) * sin t ^ 2) = lam j := by
  have he (t : ℝ) : cos t^(2*j) * sin t^2 = cos t^(2*j) - cos t^(2*j+2) := by
    rw [Real.sin_sq,pow_add]
    ring
  have hs : (2*(j:ℝ)+1) * (∫ t in 0..2*π, cos t ^ (2*j) * sin t ^ 2) =
      (∫ t in 0..2*π, cos t ^ (2*j+2)) := by
    have hi := integral_cos_pow_aux (a := 0) (b := 2*π) (2*j)
    rw [Real.sin_zero,Real.sin_two_pi] at hi
    push_cast at hi
    simp only [he]
    rw [integral_sub]
    · linarith only [hi]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [div_mul_eq_mul_div,hs,← Nat.mul_succ,cos_cycle,lam]
  field_simp

end Rotor.WLead
end
