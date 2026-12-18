import MMomentCritical

/-! The harmonic coefficient used in the implicit equations is the
energy coefficient, including the prefactor πz/2. -/
noncomputable section
namespace Rotor.WLead

def F (n : ℕ) (β z : ℝ) := (Real.pi*z/2) * lead n β z
def FZ (n : ℕ) (β z : ℝ) :=
  Real.pi/2 * lead n β z + (Real.pi*z/2) * leadZ n β z
def FZZ (n : ℕ) (β z : ℝ) :=
  Real.pi * leadZ n β z + (Real.pi*z/2) * leadZZ n z

variable {n : ℕ}

theorem F_z (n : ℕ) (β z : ℝ) : HasDerivAt (F n β) (FZ n β z) z := by
  have h : HasDerivAt (fun x => Real.pi*x/2) (Real.pi/2) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul Real.pi).div_const 2
  exact h.mul (lead_d n β z)

theorem F_zz (hn : 3 ≤ n) (β z : ℝ) : HasDerivAt (FZ n β) (FZZ n β z) z := by
  have h : HasDerivAt (fun x => Real.pi*x/2) (Real.pi/2) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul Real.pi).div_const 2
  convert! ((lead_d n β z).const_mul (Real.pi/2)).add
    (h.mul (leadZ_d hn β z)) using 1
  unfold FZZ
  ring

theorem F_beta (n : ℕ) (β z : ℝ) :
    HasDerivAt (fun b => F n b z) (Real.pi*z/2 * (lam 1*z)) β := by
  convert! (((((hasDerivAt_id' β).const_mul (lam 1)).mul_const z).const_add
    (lam n*z^n-lam 2*z^2)).const_mul (Real.pi*z/2)) using 1
  ring

theorem derivatives (hn : 3 ≤ n) (β z : ℝ) :
    deriv (F n β) z = FZ n β z ∧
    deriv (deriv (F n β)) z = FZZ n β z ∧
    deriv (fun b => F n b z) β = Real.pi*z/2 * (lam 1*z) := by
  have he : deriv (F n β) = FZ n β := funext fun x => (F_z n β x).deriv
  rw [he,(F_zz hn β z).deriv,(F_beta n β z).deriv]
  exact ⟨rfl,rfl,rfl⟩

theorem nondegenerate {n : ℕ} (hn : 3 ≤ n) :
    0 < zStar n ∧ 0 < kappa n ∧ F n (kappa n) (zStar n) = 0 ∧
    deriv (F n (kappa n)) (zStar n) = 0 ∧
    0 < deriv (deriv (F n (kappa n))) (zStar n) ∧
    0 < deriv (fun β => F n β (zStar n)) (kappa n) := by
  obtain ⟨he,hz,hzz⟩ := lead_critical hn
  obtain ⟨h₁,h₂,h₃⟩ := derivatives hn (kappa n) (zStar n)
  have ht : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
  have hp := div_pos (mul_pos Real.pi_pos (zStar_pos hn)) two_pos
  rw [h₁,h₂,h₃,F,FZ,FZZ,he,hz,hzz]
  simp only [mul_zero,add_zero,zero_add]
  exact ⟨zStar_pos hn,kappa_pos hn,trivial,trivial,mul_pos hp (mul_pos (sub_pos.mpr ht) (lam_pos 2)),
    mul_pos hp (mul_pos (lam_pos 1) (zStar_pos hn))⟩

end Rotor.WLead
