import MMomentForms

/-! The factor 1/(2j+1) is an integral with respect to a new variable
on [0,1]. Thus even one positive value of z yields strict inequalities
for both moment matrices of every finite order. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.MMoment

def single (z : ℝ) (j : ℕ) := z^j / (2*(j:ℝ)+1)

variable {z T : ℝ} {q : ℕ} {u : Vec q}

theorem uniform_single (z : ℝ) (i : ℕ) :
    (∫ t in (0:ℝ)..1, (z*t^2)^i) = single z i := by
  simp_rw [mul_pow,← pow_mul]
  rw [intervalIntegral.integral_const_mul,integral_pow,single]
  simp [div_eq_mul_inv]

theorem uniform_slack (z T : ℝ) (i : ℕ) :
    (∫ t in (0:ℝ)..1, (T-z*t^2)*(z*t^2)^i) = slack T (single z) i := by
  have h (j : ℕ) : Continuous (fun t : ℝ => (z*t^2)^j) := by fun_prop
  have he (t : ℝ) : (T-z*t^2)*(z*t^2)^i = T*(z*t^2)^i - (z*t^2)^(i+1) := by ring
  simp_rw [he]
  have hT : Continuous (fun t : ℝ => T * (z*t^2)^i) := by fun_prop
  rw [intervalIntegral.integral_sub (hT.intervalIntegrable _ _)
    ((h (i+1)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    uniform_single,uniform_single,slack]

theorem local_form {g : ℝ → ℝ} (hz : 0 < z) (hu : u ≠ 0) (r : ℕ)
    (hg : Continuous g) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < g t) :
    0 < form (fun i => ∫ t in (0:ℝ)..1, g t*(z*t^2)^i) r u := by
  have hc (i : ℕ) : ContinuousOn (fun t : ℝ => g t*(z*t^2)^i) (Icc 0 1) := by fun_prop
  rw [form_integral zero_lt_one hc]
  simp_rw [form_power]
  apply integral_positive zero_lt_one
  · unfold value
    fun_prop
  · intro t ht
    have ht' := hp t ht
    positivity
  obtain ⟨t,ht,hv⟩ := value_some hu hz
  exact ⟨t,ht,mul_pos (mul_pos (hp t ht) (pow_pos (mul_pos hz (pow_pos ht.1 2)) _))
    (sq_pos_of_ne_zero hv)⟩

theorem single_pos (hz : 0 < z) (hu : u ≠ 0) (r : ℕ) :
    0 < form (single z) r u := by
  have h := local_form (g := fun _ => 1) hz hu r continuous_const (fun _ _ => one_pos)
  simpa only [one_mul,uniform_single] using h

theorem single_slack_pos (hz : z ∈ Ioc 0 T) (hu : u ≠ 0) (r : ℕ) :
    0 < form (slack T (single z)) r u := by
  have hp (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < T-z*t^2 := by
    have ht' : t^2 < 1 := by nlinarith [ht.1,ht.2]
    exact sub_pos.mpr ((mul_lt_of_lt_one_right hz.1 ht').trans_le hz.2)
  simpa only [uniform_slack] using
    local_form (g := fun t => T-z*t^2) hz.1 hu r (by fun_prop) hp

end Rotor.MMoment
