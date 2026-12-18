import WLeadLam

/-! The limiting fold of the scaled displacement. The power in zStar
is the real reciprocal of the positive integer n-2. -/
noncomputable section
namespace Rotor.WLead

def scalePower (n : ℕ) := lam 2 / (((n:ℝ)-1) * lam n)
def zStar (n : ℕ) := (scalePower n) ^ (((n-2:ℕ):ℝ)⁻¹)
def kappa (n : ℕ) := ((n:ℝ)-2) / ((n:ℝ)-1) * (lam 2 / lam 1) * zStar n

def leadZ (n : ℕ) (β z : ℝ) : ℝ :=
  lam n * n * z^(n-1) - 2 * lam 2 * z + lam 1 * β
def leadZZ (n : ℕ) (z : ℝ) : ℝ :=
  lam n * n * ((n:ℝ)-1) * z^(n-2) - 2 * lam 2

variable {n : ℕ}

theorem scalePower_pos (hn : 3 ≤ n) : 0 < scalePower n := by
  have h : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (lam_pos _) (mul_pos (sub_pos.mpr h) (lam_pos _))

theorem zStar_pos (hn : 3 ≤ n) : 0 < zStar n := Real.rpow_pos_of_pos (scalePower_pos hn) _

theorem zStar_pow (hn : 3 ≤ n) : zStar n ^ (n-2) = scalePower n :=
  Real.rpow_inv_natCast_pow (scalePower_pos hn).le (by omega : n-2 ≠ 0)

theorem kappa_pos (hn : 3 ≤ n) : 0 < kappa n := by
  have h : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr h) (by linarith))
    (div_pos (lam_pos _) (lam_pos _))) (zStar_pos hn)

theorem lead_d (n : ℕ) (β z : ℝ) : HasDerivAt (lead n β) (leadZ n β z) z := by
  have dx := hasDerivAt_id' z
  convert! (((dx.pow n).const_mul (lam n)).sub
    ((dx.pow 2).const_mul (lam 2))).add (dx.const_mul (lam 1*β)) using 1
  unfold leadZ
  norm_num
  ring

theorem leadZ_d (hn : 3 ≤ n) (β z : ℝ) :
    HasDerivAt (leadZ n β) (leadZZ n z) z := by
  have dx := hasDerivAt_id' z
  convert! ((((dx.pow (n-1)).const_mul (lam n*n)).sub
    (dx.const_mul (2*lam 2))).add_const (lam 1*β)) using 1
  unfold leadZZ
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,show n-1-1 = n-2 by omega]
  ring

theorem lead_critical (hn : 3 ≤ n) :
    lead n (kappa n) (zStar n) = 0 ∧ leadZ n (kappa n) (zStar n) = 0 ∧
    leadZZ n (zStar n) = ((n:ℝ)-2) * lam 2 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₁ := (sub_pos.mpr hn').ne'
  have hl := (lam_pos n).ne'
  have ho := (lam_pos 1).ne'
  have eq : zStar n ^ n = scalePower n * zStar n ^ 2 := by
    rw [← zStar_pow hn,← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have eq' : zStar n ^ (n-1) = scalePower n * zStar n := by
    rw [← zStar_pow hn,← pow_succ,show n-2+1 = n-1 by omega]
  unfold lead leadZ leadZZ
  rw [eq,eq',zStar_pow hn]
  unfold kappa scalePower
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem zStar_three : zStar 3 = 4/7 := by
  have h := zStar_pow (n := 3) le_rfl
  norm_num [scalePower,lam_two,lam_three] at h ⊢
  exact h

theorem kappa_three : kappa 3 = 5/21 := by
  norm_num [kappa,lam_one,lam_two,zStar_three]

theorem zStar_four : zStar 4 = Real.sqrt (80/189) := by
  have h := zStar_pow (n := 4) (by decide)
  norm_num [scalePower,lam_two,lam_four] at h
  exact (Real.sqrt_sq (zStar_pos (n := 4) (by decide)).le).symm.trans (congrArg Real.sqrt h)

theorem kappa_four : kappa 4 = 5/9 * Real.sqrt (80/189) := by
  rw [kappa,zStar_four,lam_two,lam_one]
  push_cast
  ring

end Rotor.WLead
