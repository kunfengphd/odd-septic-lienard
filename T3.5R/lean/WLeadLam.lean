import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Even moments of the harmonic oscillator on its positive half-flight. -/
open Real intervalIntegral
noncomputable section
namespace Rotor.WLead

def lam (j : ℕ) : ℝ := 2 * (Nat.centralBinom (j+1) : ℝ) / 4^(j+1)

theorem lam_formula (j : ℕ) :
    lam j = (2:ℝ) / 4^(j+1) * Nat.choose (2*j+2) (j+1) := by
  unfold lam
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(j+1)=2*j+2 by ring]
  ring

theorem lam_pos (j : ℕ) : 0 < lam j := by
  unfold lam
  have := Nat.centralBinom_pos (j+1)
  positivity

theorem lam_zero : lam 0 = 1 := by norm_num [lam,Nat.centralBinom,Nat.choose]
theorem lam_one : lam 1 = 3/4 := by norm_num [lam,Nat.centralBinom,Nat.choose]
theorem lam_two : lam 2 = 5/8 := by norm_num [lam,Nat.centralBinom,Nat.choose]
theorem lam_three : lam 3 = 35/64 := by norm_num [lam,Nat.centralBinom,Nat.choose]
theorem lam_four : lam 4 = 63/128 := by norm_num [lam,Nat.centralBinom,Nat.choose]

theorem cos_even (j : ℕ) :
    (∫ t in -(π/2)..π/2, cos t ^ (2*j)) = π * (Nat.centralBinom j : ℝ) / 4^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ((j:ℝ)+1) * (Nat.centralBinom (j+1) : ℝ) =
        2 * (2 * (j:ℝ)+1) * (Nat.centralBinom j : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    rw [Nat.mul_succ,integral_cos_pow,ih,Real.cos_neg,Real.cos_pi_div_two,
      zero_pow (Nat.succ_ne_zero _),pow_succ]
    push_cast
    have h' : 0 < 2 * (j:ℝ) + 2 := by positivity
    field_simp
    linarith [congrArg (fun v : ℝ => π * v) h]

theorem harmonic_moment (j : ℕ) (r : ℝ) :
    (∫ t in -(π/2)..π/2, (r * cos t)^2 * (r * cos t)^(2*j)) =
    (π/2) * r^2 * lam j * (r^2)^j := by
  have he (t : ℝ) : (r * cos t)^2 * (r * cos t)^(2*j) =
      (r^2 * (r^2)^j) * cos t ^ (2*(j+1)) := by
    rw [mul_pow,mul_pow,← pow_mul,Nat.mul_succ,pow_add]
    ring
  simp only [he,intervalIntegral.integral_const_mul,cos_even,lam]
  ring

def wave (z t : ℝ) := √z * cos t
def lead (n : ℕ) (β z : ℝ) := lam n * z^n - lam 2 * z^2 + lam 1 * β * z

theorem harmonic_lead (n : ℕ) (β : ℝ) {z : ℝ} (hz : 0 < z) :
    2/(π*z) * (∫ t in -(π/2)..π/2,
      wave z t ^ 2 * (wave z t ^ (2*n) - wave z t ^ 4 + β * wave z t ^ 2)) =
    lead n β z := by
  have he (t : ℝ) : wave z t ^ 2 * (wave z t ^ (2*n) - wave z t ^ 4 + β * wave z t ^ 2) =
      wave z t ^ 2 * wave z t ^ (2*n) - wave z t ^ 2 * wave z t ^ (2*2) +
        β * (wave z t ^ 2 * wave z t ^ (2*1)) := by ring
  simp only [he]
  unfold wave
  rw [integral_add,integral_sub,intervalIntegral.integral_const_mul,harmonic_moment n,
    harmonic_moment 2,harmonic_moment 1,Real.sq_sqrt hz.le]
  · unfold lead
    field_simp
  all_goals apply Continuous.intervalIntegrable; fun_prop

end Rotor.WLead
end
