import MMomentInterp

/-! Three simple positive zeros of the scaled energy. The prefactor
πz/2 retains its zero at the origin, which is excluded from the count. -/
noncomputable section
namespace Rotor.WLead

def abcA (n : ℕ) := -lam n * secondDiff n / lam 2
def abcB (n : ℕ) := lam n * (3 * secondDiff n - firstDiff n) / lam 1
def abcC (n : ℕ) := -lam n * quadratic n 0
def abcEnergy (n : ℕ) (a b c z : ℝ) :=
  (lam n * z^n + a * lam 2 * z^2 + b * lam 1 * z + c) * (Real.pi*z/2)

variable {n : ℕ} {z : ℝ}

theorem abc_signs (hn : 3 ≤ n) :
    abcA n < 0 ∧ 0 < abcB n ∧ abcC n < 0 :=
  ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (lam_pos _))
    (second_pos (by omega))) (lam_pos _),
    div_pos (mul_pos (lam_pos _) (sub_pos.mpr (second_dominates hn))) (lam_pos _),
    mul_neg_of_neg_of_pos (neg_neg_of_pos (lam_pos _)) (quadratic_zero_pos hn)⟩

theorem abc_eq (n : ℕ) (z : ℝ) :
    abcEnergy n (abcA n) (abcB n) (abcC n) z =
      lam n * (z^n - quadratic n z) * (Real.pi*z/2) := by
  unfold abcEnergy abcA abcB abcC
  rw [div_mul_cancel₀ _ (lam_pos 2).ne',div_mul_cancel₀ _ (lam_pos 1).ne']
  unfold quadratic
  ring

theorem abc_roots (hn : 3 ≤ n) (hz : 0 < z) :
    abcEnergy n (abcA n) (abcB n) (abcC n) z = 0 ↔
      z = 1 ∨ z = 2 ∨ z = 3 := by
  have ht := div_pos (mul_pos Real.pi_pos hz) two_pos
  rw [abc_eq,factor_remainder]
  simp only [nodes,mul_eq_zero,sub_eq_zero,(lam_pos n).ne',
    (remainder_pos hn hz.le).ne',ht.ne',false_or,or_false,or_assoc]

theorem abc_node_derivative (n : ℕ) (hz : nodes z = 0) :
    HasDerivAt (abcEnergy n (abcA n) (abcB n) (abcC n))
      (lam n * ((3*z^2-12*z+11)*remainder n z) * (Real.pi*z/2)) z := by
  have h := ((node_derivative n z hz).const_mul (lam n)).mul
    (((hasDerivAt_id' z).const_mul Real.pi).div_const 2)
  have he : z^n - quadratic n z = 0 := by rw [factor_remainder,hz,zero_mul]
  simp only [he,mul_zero,zero_mul,add_zero] at h
  rw [funext (abc_eq n)]
  exact h

theorem abc_at_nodes (hn : 3 ≤ n) (z : ℝ) (hz : z = 1 ∨ z = 2 ∨ z = 3) :
    abcEnergy n (abcA n) (abcB n) (abcC n) z = 0 ∧
    deriv (abcEnergy n (abcA n) (abcB n) (abcC n)) z ≠ 0 := by
  have hp : 0 < z := by rcases hz with rfl|rfl|rfl <;> norm_num
  have hh : nodes z = 0 := by rcases hz with rfl|rfl|rfl <;> norm_num [nodes]
  have hd : 3*z^2-12*z+11 ≠ 0 := by rcases hz with rfl|rfl|rfl <;> norm_num
  refine ⟨(abc_roots hn hp).mpr hz,?_⟩
  rw [(abc_node_derivative n hh).deriv]
  exact mul_ne_zero (mul_ne_zero (lam_pos n).ne'
    (mul_ne_zero hd (remainder_pos hn hp.le).ne')) (div_pos (mul_pos Real.pi_pos hp) two_pos).ne'

theorem abc_simple {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b c : ℝ, a < 0 ∧ 0 < b ∧ c < 0 ∧ ∀ z : ℝ, (z = 1 ∨ z = 2 ∨ z = 3) →
      abcEnergy n a b c z = 0 ∧ deriv (abcEnergy n a b c) z ≠ 0 :=
  ⟨abcA n,abcB n,abcC n,(abc_signs hn).1,(abc_signs hn).2.1,(abc_signs hn).2.2,
    abc_at_nodes hn⟩

end Rotor.WLead
