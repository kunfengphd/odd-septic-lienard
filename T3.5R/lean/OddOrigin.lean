import OddGlobal
import OddRootsTail

/-! The endpoint z = 0 is outside the positive-root classification.
Its exact order is determined by the first nonzero coefficient. -/
open Set Rotor.AnalyticFlow Rotor.OddJet
open scoped ENat
noncomputable section
namespace Rotor.OddRoots

theorem eval_analytic (p : Polynomial ℝ) (z : ℝ) :
    AnalyticAt ℝ (fun x => p.eval x) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial j d =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow _)

theorem tail_order {l : Tail} (hn : poly l ≠ 0) :
    analyticOrderAt (T l) 0 = ((poly l).natTrailingDegree : ℕ∞) := by
  let n := (poly l).natTrailingDegree
  have hd : Polynomial.X ^ n ∣ poly l :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨q,hq⟩ := hd
  have h₀ : (poly l).coeff n ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hn
  have hq₀ : q.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_X_pow_mul q n 0,
      zero_add,← hq]
    exact h₀
  have hf : T l = (id : ℝ → ℝ)^n * (fun x => q.eval x) := by
    funext x
    rw [← eval_poly,hq]
    simp
  rw [hf,analyticOrderAt_mul (analyticAt_id.pow n) (eval_analytic q 0),
    (eval_analytic q 0).analyticOrderAt_eq_zero.mpr hq₀,analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id]
  simp [n]

theorem tail_order_lower {l : Tail} (hl : High l) (hne : poly l ≠ 0) :
    3 ≤ (poly l).natTrailingDegree := by
  by_contra! h
  exact (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne) (low_coeff hl h)

theorem derivatives_at_zero {l : Tail} (hl : High l) (a b c : ℝ) :
    deriv (P l a b c) 0 = 3*b ∧ deriv (deriv (P l a b c)) 0 = 10*a := by
  have H (z : ℝ) : AnalyticAt ℝ (T l) z := by
    rw [show T l = fun x => (poly l).eval x from funext (fun x => (eval_poly l x).symm)]
    exact eval_analytic _ _
  have h₁ : deriv (P l a b c) = P₁ l a b := by
    funext z
    have hz := hasDerivAt_id' z
    have h := ((((H z).differentiableAt.hasDerivAt.add
      ((hz.pow 2).const_mul (5*a))).add (hz.const_mul (3*b))).add_const c)
    exact h.deriv.trans (by simp only [P₁,Nat.cast_ofNat,Nat.reduceSub]; ring)
  have hg := ((((H 0).deriv.differentiableAt.hasDerivAt).add
    ((hasDerivAt_id' (0 : ℝ)).const_mul (10*a))).add_const (3*b))
  rw [h₁]
  obtain ⟨_,h,h'⟩ := vanishing hl
  constructor
  · simp [P₁,h]
  · exact hg.deriv.trans (by simp [h'])

theorem origin_order {l : Tail} (hl : High l) (hne : poly l ≠ 0) (a b c : ℝ) :
    analyticOrderAt (P l a b c) 0 =
      if c ≠ 0 then 0 else if b ≠ 0 then 1 else if a ≠ 0 then 2
      else ((poly l).natTrailingDegree : ℕ∞) := by
  have ha : AnalyticAt ℝ (P l a b c) 0 := by
    have hT : AnalyticAt ℝ (T l) 0 := by
      rw [show T l = fun x => (poly l).eval x from funext (fun x => (eval_poly l x).symm)]
      exact eval_analytic _ _
    exact ((hT.add (analyticAt_const.mul (analyticAt_id.pow 2))).add
      (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  have hz := at_zero hl a b c
  obtain ⟨h₁,h₂⟩ := derivatives_at_zero hl a b c
  split
  · exact ha.analyticOrderAt_eq_zero.mpr (hz.trans_ne ‹c ≠ 0›)
  have h₀ := hz.trans (not_ne_iff.mp ‹¬ c ≠ 0›)
  split
  · exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀
      (h₁.trans_ne (mul_ne_zero (by norm_num) ‹b ≠ 0›))
  have hb := not_ne_iff.mp ‹¬ b ≠ 0›
  split
  · rw [← OddOrbit.order_step ha h₀,ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by rw [h₁,hb,mul_zero]) (h₂.trans_ne (mul_ne_zero (by norm_num) ‹a ≠ 0›))]
    norm_num
  · have he : P l a b c = T l := by
      funext x
      simp [P,not_ne_iff.mp ‹¬ a ≠ 0›,hb,not_ne_iff.mp ‹¬ c ≠ 0›]
    rw [he]
    exact tail_order hne

end Rotor.OddRoots

namespace Rotor.OddOrbit

theorem force_factored (μ : Model) (x : ℝ) :
    force μ x = μ.ε * (x * (OddRoots.R μ.tail (x^2) + μ.a*x^4 + μ.b*x^2 + μ.c)) := by
  simp only [force,friction,knobs,OddRoots.high_eq]
  ring

end Rotor.OddOrbit
end
