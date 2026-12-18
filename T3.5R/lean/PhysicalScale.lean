import OrbitThreshold
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Thresholds for the orbit set in the physical differential equation.
The extension by zero is explicit. Scaling does not require a separate
existence theorem for the cut at either set of coefficients.
-/
noncomputable section
namespace Septic.Fold

variable {ε a b q C : ℝ}

/-- Select the unique positive upper cut when it exists, and zero otherwise. -/
def height (ε a b : ℝ) : ℝ := by
  classical
  exact if h : ∃ c, IsCut ε a b c then h.choose else 0

theorem height_of_cut (h : IsCut ε a b C) : height ε a b = C := by
  classical
  have he : ∃ c, IsCut ε a b c := ⟨C,h⟩
  unfold height
  rw [dite_eq_left he]
  exact cut_unique he.choose_spec h

theorem height_of_no_cut (h : ¬∃ c, IsCut ε a b c) : height ε a b = 0 := by
  classical
  unfold height
  rw [dite_eq_right h]

theorem cut_unscale (hq : 0 < q) (h : IsCut ε (q^2*a) (q^4*b) C) :
    IsCut (ε*q^6) a b ((q⁻¹)^6*C) := by
  have e : ε*q^6*(q⁻¹)^6 = ε := by rw [inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ hq.ne')]
  have ea : (q⁻¹)^2*(q^2*a) = a := by rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hq.ne')]
  have eb : (q⁻¹)^4*(q^4*b) = b := by rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hq.ne')]
  have hh : IsCut (ε*q^6*(q⁻¹)^6) (q^2*a) (q^4*b) C := e.symm ▸ h
  have hh' := cut_scale (ε := ε*q^6) (inv_pos.mpr hq) hh
  rwa [ea,eb] at hh'

theorem height_scale (hq : 0 < q) :
    height ε (q^2*a) (q^4*b) = q^6*height (ε*q^6) a b := by
  by_cases he : ∃ c, IsCut (ε*q^6) a b c
  · obtain ⟨c,hc⟩ := he
    rw [height_of_cut (cut_scale hq hc),height_of_cut hc]
  · have he' : ¬∃ c, IsCut ε (q^2*a) (q^4*b) c := by
      rintro ⟨c,hc⟩
      exact he ⟨_,cut_unscale hq hc⟩
    rw [height_of_no_cut he',height_of_no_cut he,mul_zero]

/-- At positive p the polynomial with leading coefficient p is obtained
by multiplying the monic polynomial and dividing the other coefficients.
The value at zero is a convention, not the quintic limiting extension. -/
def normHeight (p η A B : ℝ) : ℝ := p * height (p*η) (A/p) (B/p)

/-- The scales are fixed at a,b, while the evaluation point A',B' varies
freely. This form allows differentiation in either nearby coefficient. -/
theorem height_normalize (ε A' B' : ℝ) (ha : 0 < a) (hb : b < 0) :
    height ε A' B' =
      (b^2/a) * normHeight (-b/a^2) (ε*(b^2/a)) (A'/a) (B'/(-b)) := by
  let q := Real.sqrt (-b/a)
  have hpos := div_pos (neg_pos.mpr hb) ha
  have hq : 0 < q := Real.sqrt_pos.2 hpos
  have h2 : q^2 = -b/a := Real.sq_sqrt hpos.le
  have h4 : q^4 = (-b/a)^2 := by rw [← h2]; ring
  have h6 : q^6 = (b^2/a)*(-b/a^2) := by
    rw [show q^6 = (q^2)^3 by ring, h2]
    field_simp
  have he : ε*q^6 = (-b/a^2)*(ε*(b^2/a)) := by rw [h6]; ring
  have hu : q^2*((A'/a)/(-b/a^2)) = A' := by rw [h2]; field_simp [hb.ne]
  have hv : q^4*((B'/(-b))/(-b/a^2)) = B' := by rw [h4]; field_simp [hb.ne]
  have h := height_scale (ε := ε) (a := (A'/a)/(-b/a^2))
    (b := (B'/(-b))/(-b/a^2)) hq
  rw [hu,hv,he,h6,mul_assoc] at h
  exact h

#print axioms height_of_cut
#print axioms height_of_no_cut
#print axioms cut_unscale
#print axioms height_scale
#print axioms height_normalize
end Septic.Fold
end
