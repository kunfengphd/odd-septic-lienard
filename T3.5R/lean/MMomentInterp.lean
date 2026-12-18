import WLeadLam

/-! Newton interpolation at 1, 2 and 3. The recursion produces a
positive factor in the remainder, giving simplicity and excluding
other nonnegative roots without a root count. -/
noncomputable section
namespace Rotor.WLead

def firstDiff (n : ℕ) : ℝ := 2^n - 1
def secondDiff : ℕ → ℝ
  | 0 => 0
  | n+1 => 3*secondDiff n + firstDiff n

def quadratic (n : ℕ) (z : ℝ) :=
  1 + firstDiff n * (z-1) + secondDiff n * (z-1) * (z-2)
def nodes (z : ℝ) := (z-1)*(z-2)*(z-3)
def remainder : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, z => z * remainder n z + secondDiff n

variable {n : ℕ} {z : ℝ}

theorem first_step (n : ℕ) : firstDiff (n+1) = 2 * firstDiff n + 1 := by
  unfold firstDiff
  rw [pow_succ]
  ring

theorem first_nonneg (n : ℕ) : 0 ≤ firstDiff n :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem first_pos (n : ℕ) : 0 < firstDiff (n+1) := by
  rw [first_step]
  linarith [first_nonneg n]

theorem second_nonneg (n : ℕ) : 0 ≤ secondDiff n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [secondDiff]
    linarith [first_nonneg n]

theorem second_pos (hn : 2 ≤ n) : 0 < secondDiff n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,secondDiff]
  linarith [second_nonneg (k+1),first_pos k]

theorem second_dominates (hn : 3 ≤ n) : firstDiff n < 3 * secondDiff n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [first_step,secondDiff]
    have hh : 1 ≤ firstDiff n := by
      cases n with
      | zero => omega
      | succ k => rw [first_step]; linarith [first_nonneg k]
    linarith [second_pos (n := n) (by omega)]

theorem remainder_nonneg (n : ℕ) (hz : 0 ≤ z) : 0 ≤ remainder n z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [remainder]
    exact add_nonneg (mul_nonneg hz ih) (second_nonneg n)

theorem remainder_pos (hn : 3 ≤ n) (hz : 0 ≤ z) : 0 < remainder n z := by
  cases n with
  | zero => omega
  | succ n =>
    rw [remainder]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hz (remainder_nonneg _ hz)) (second_pos (by omega))

theorem factor_remainder (n : ℕ) (z : ℝ) :
    z^n - quadratic n z = nodes z * remainder n z := by
  induction n with
  | zero => norm_num [quadratic,firstDiff,secondDiff,remainder]
  | succ n ih =>
    have he : z^n = quadratic n z + nodes z * remainder n z := by linarith
    rw [pow_succ,he,remainder]
    unfold quadratic nodes
    rw [first_step,secondDiff]
    ring

theorem quadratic_at_nodes (n : ℕ) :
    quadratic n 1 = 1 ∧ quadratic n 2 = 2^n ∧ quadratic n 3 = 3^n := by
  have h (z : ℝ) (hz : nodes z = 0) : quadratic n z = z^n := by
    have hq := factor_remainder n z
    rw [hz,zero_mul] at hq
    exact (sub_eq_zero.mp hq).symm
  exact ⟨(h 1 (by norm_num [nodes])).trans (one_pow _),
    h 2 (by norm_num [nodes]),h 3 (by norm_num [nodes])⟩

theorem quadratic_unique (n : ℕ) (a b c : ℝ)
    (h₁ : a+b+c = 1) (h₂ : 4*a+2*b+c = 2^n) (h₃ : 9*a+3*b+c = 3^n) :
    ∀ z : ℝ, a*z^2+b*z+c = quadratic n z := by
  obtain ⟨x,y,w⟩ := quadratic_at_nodes n
  unfold quadratic at x y w
  have ha : a = secondDiff n := by linarith
  have hb : b = firstDiff n - 3*secondDiff n := by linarith
  have hc : c = 1-firstDiff n + 2*secondDiff n := by linarith
  intro z
  rw [ha,hb,hc,quadratic]
  ring

theorem quadratic_zero_pos (hn : 3 ≤ n) : 0 < quadratic n 0 := by
  have he := factor_remainder n 0
  rw [zero_pow (by omega : n ≠ 0)] at he
  unfold nodes at he
  linarith [remainder_pos hn (le_refl 0)]

theorem remainder_diff (n : ℕ) (z : ℝ) : DifferentiableAt ℝ (remainder n) z := by
  induction n with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    exact ((hasDerivAt_id' z).differentiableAt.mul ih).add_const _

theorem nodes_d (z : ℝ) : HasDerivAt nodes (3*z^2-12*z+11) z := by
  have h := hasDerivAt_id' z
  convert! (((h.sub_const 1).mul (h.sub_const 2)).mul (h.sub_const 3)) using 1
  simp only [Pi.mul_apply]
  ring

theorem node_derivative (n : ℕ) (z : ℝ) (hz : nodes z = 0) :
    HasDerivAt (fun x => x^n - quadratic n x) ((3*z^2-12*z+11)*remainder n z) z := by
  simp_rw [factor_remainder]
  have h := (nodes_d z).mul (remainder_diff n z).hasDerivAt
  rw [hz,zero_mul,add_zero] at h
  exact h

end Rotor.WLead
