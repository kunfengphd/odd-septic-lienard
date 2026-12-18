import OddCandidates

/-! Exact analytic multiplicities on the open two-hit domain.
The fourth mark tests vanishing through the third derivative. A bound
of three marks thus rules out higher order and identically zero germs. -/
open Set T35.SchwarzGlobal
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

def orders (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ ×ₗ ℕ) :=
  {p | (ofLex p).1 ∈ I ∧ ((ofLex p).2 : ℕ∞) < analyticOrderAt f (ofLex p).1}

variable {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}

theorem weight_bound (ht : t ∈ I) (hb : (marks f I).encard ≤ 3) : weight f t < 4 := by
  by_contra! h
  let ι (j : Fin 4) : ℝ ×ₗ ℕ := toLex (t,j.val)
  have hm : MapsTo ι univ (marks f I) :=
    fun j _ => ⟨ht,j.isLt.trans_le h⟩
  have hi : InjOn ι univ := by
    intro i _ j _ he
    exact Fin.ext (congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) he)
  have bad := (encard_le_encard_of_injOn hm hi).trans hb
  norm_num [ENat.card_eq_coe_fintype_card] at bad

theorem order_step (ha : AnalyticAt ℝ f t) (hz : f t = 0) :
    analyticOrderAt (deriv f) t + 1 = analyticOrderAt f t := by
  simpa [hz] using ha.analyticOrderAt_deriv_add_one

/-- The truncated derivative count is exact at every point of the domain. -/
theorem order_weight (ha : AnalyticAt ℝ f t) (ht : t ∈ I) (hb : (marks f I).encard ≤ 3) :
    analyticOrderAt f t = (weight f t : ℕ∞) := by
  by_cases h₀ : f t = 0
  · by_cases h₁ : deriv f t = 0
    · by_cases h₂ : deriv (deriv f) t = 0
      · have h₃ : deriv (deriv (deriv f)) t ≠ 0 := by
          intro hz
          have h := weight_bound ht hb
          simp [weight,h₀,h₁,h₂,hz] at h
        rw [← order_step ha h₀,← order_step ha.deriv h₁,
          ha.deriv.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₂ h₃]
        norm_num [weight,h₀,h₁,h₂,h₃]
      · rw [← order_step ha h₀,ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₁ h₂]
        norm_num [weight,h₀,h₁,h₂]
    · rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ h₁]
      simp [weight,h₀,h₁]
  · rw [ha.analyticOrderAt_eq_zero.mpr h₀]
    simp [weight,h₀]

theorem orders_eq_marks (ha : ∀ t ∈ I, AnalyticAt ℝ f t) (hb : (marks f I).encard ≤ 3) :
    orders f I = marks f I := by
  ext p
  change ((ofLex p).1 ∈ I ∧ ((ofLex p).2 : ℕ∞) < analyticOrderAt f (ofLex p).1) ↔
    ((ofLex p).1 ∈ I ∧ (ofLex p).2 < weight f (ofLex p).1)
  apply and_congr_right
  intro ht
  rw [order_weight (ha _ ht) ht hb,Nat.cast_lt]

theorem orders_le (ha : ∀ t ∈ I, AnalyticAt ℝ f t) (hb : (marks f I).encard ≤ 3) :
    orders f I ⊆ marks f I :=
  (orders_eq_marks ha hb).subset

end Rotor.OddOrbit
end
