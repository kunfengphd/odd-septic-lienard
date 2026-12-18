import WLeadCompact

/-! Explicit coordinates for the minimum of the averaged cubic.
The positive square root of the discriminant selects the larger critical
point. Its value is strictly negative in the stated open domain. -/
open Real
noncomputable section
namespace Rotor.Joint
open Drift

def openDomain (a b : ℝ) := (0 ≤ a ∧ b < 0) ∨ (a < 0 ∧ b < 5*a^2/21)
def average (a b x : ℝ) := WLead.cubic 1 a b 0 x

variable {a b α p : ℝ}

theorem positive_critical (h : openDomain a b) :
    ∃ α : ℝ, 0 < α ∧ -4*a/7 < α ∧ 105*α^2 + 80*a*α + 48*b = 0 := by
  let D := 1600*a^2-5040*b
  have hd : 0 < D := by
    unfold D
    rcases h with h|h
    · linarith [h.2,sq_nonneg a]
    · linarith [h.2,sq_pos_of_neg h.1]
  have he : (√D)^2 = 1600*a^2-5040*b := Real.sq_sqrt hd.le
  refine ⟨(√D-40*a)/105,?_,?_,?_⟩
  · rcases h with h|h
    · by_contra! hn
      have hx : √D ≤ 40*a := by linarith
      have hb := pow_le_pow_left₀ (sqrt_nonneg D) hx 2
      linarith [h.2]
    linarith [sqrt_pos.mpr hd,h.1]
  · rcases h with h|h
    · linarith [h.1,sqrt_pos.mpr hd]
    by_contra! hn
    have hx : √D ≤ -20*a := by linarith
    have hb := pow_le_pow_left₀ (sqrt_nonneg D) hx 2
    linarith [h.2]
  linear_combination he/105

theorem averaged_minimum (hα : 0 < α) (ht : -4*a/7 < α)
    (hs : 105*α^2 + 80*a*α + 48*b = 0) :
    average a b α < 0 ∧ deriv (average a b) α = 0 ∧
      ∀ x : ℝ, 0 ≤ x → x ≠ α → average a b α < average a b x := by
  have e (x : ℝ) : average a b x - average a b α =
      (x-α)^2 * (35/64*x + 35/32*α + 5/8*a) := by
    unfold average WLead.cubic
    linear_combination (x-α)/64*hs
  have m (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ α) : average a b α < average a b x := by
    rw [← sub_pos,e]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)
  refine ⟨by simpa [average,WLead.cubic] using m 0 le_rfl hα.ne,?_,m⟩
  have h : average a b = WLead.cubic 1 a b 0 := rfl
  rw [h,WLead.cubic_d]
  linear_combination hs/64

theorem normalized_coordinates (hα : 0 < α) (ht : -4*a/7 < α)
    (hs : 105*α^2 + 80*a*α + 48*b = 0) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p*a/α = Compact.a p ∧ p*b/α^2 = Compact.b p ∧
      -p*average a b α/α^3 = Compact.c p := by
  let t := 21*α+8*a
  have ht' : 7*α < t := by unfold t; linarith
  have hpos : 0 < t := lt_trans (by positivity) ht'
  refine ⟨7*α/t,by positivity,(div_lt_one hpos).mpr ht',?_,?_,?_⟩
  · unfold Compact.a
    field_simp
    unfold t
    ring
  · unfold Compact.b
    field_simp
    unfold t
    ring_nf
    linarith
  unfold Compact.c average WLead.cubic
  field_simp
  unfold t
  linear_combination -224*α*hs

end Rotor.Joint
end
