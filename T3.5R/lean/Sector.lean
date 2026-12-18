import ScaledGauss
import FoldLimit

/-! Assembly on the actual T2 orbit-count cut. The finite-damping boxes
are interval-computer inputs. The directional data are conditions on
the two endpoint variational equations. They are not postulated axioms. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Septic.Sector
open Maxwell StrongC2 Fold Fold.Gauss FoldLimit

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Rational margins furnished outside Lean by pieces.py. -/
def Boxes : Prop :=
  ∀ p ∈ Ioc (0:ℝ) (1/1000000),
  detH (normHeight p 8) < -5/1000 ∧ 39/100 < second (normHeight p 28) 1 0 ∧
  1/10000 < detH (normHeight p 28)

/-- One actual derivative at the normalized graph for each of the
coordinate directions and their sum. -/
structure Data (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : ℝ) where
  c : ℝ
  u : ℝ
  v : ℝ
  balance : Balance p 1 (-1) c u v
  aa : Direction V W (normHeight p) u v (L p 1 (-1) u) (L p 1 (-1) v) 1 0
  bb : Direction V W (normHeight p) u v (L p 1 (-1) u) (L p 1 (-1) v) 0 1
  diag : Direction V W (normHeight p) u v (L p 1 (-1) u) (L p 1 (-1) v) 1 1

variable {a b p : ℝ}

theorem eventual_sign (h : Data V W p) (hp : 0 < p) :
    ∀ᶠ η in atTop, detH (normHeight p η) < 0 := by
  have t := determinant_tail hp h.balance h.aa h.bb h.diag
  exact t.1.eventually_lt_const t.2

theorem physical_tail (ha : 0 < a) (hb : b < 0)
    (h : Data V W (-b/a^2))
    (hq : ∀ η, 0 < η → HasQuadraticSecond (normHeight (-b/a^2) η)) :
    ∀ᶠ ε in atTop, physicalK a b ε < 0 := by
  have ht : 0 < b^2/a := div_pos (sq_pos_of_ne_zero hb.ne) ha
  have hp : 0 < -b / a^2 := div_pos (neg_pos.mpr hb) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventual_sign h hp)
  filter_upwards [eventually_ge_atTop (R / (b^2/a)), eventually_gt_atTop 0] with ε he he'
  rw [physical_scale ε ha hb (hq _ (mul_pos he' ht))]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hp 2)
    (hR _ ((div_le_iff₀ ht).mp he))) (by positivity)

/-- Explicit brackets for opposite genuine sign changes of the physical
Gaussian curvature. No weak-end expansion is needed for this result. -/
theorem switch_on_sector (ha : 0 < a) (hb : b < 0)
    (hp : -b/a^2 ≤ 1/1000000) (hbox : Boxes) (h : Data V W (-b/a^2))
    (hq : ∀ η, 0 < η → HasQuadraticSecond (normHeight (-b/a^2) η))
    (hk : AnalyticOnNhd ℝ (physicalK a b) (Ioi 0)) :
    StrictConvexH (normHeight (-b/a^2) 28) ∧
    (∃ x ∈ Ioo (8/(b^2/a)) (28/(b^2/a)), Rises (physicalK a b) x) ∧
    (∃ y > 28/(b^2/a), Rises (fun ε => -physicalK a b ε) y) := by
  have ht : 0 < b^2/a := div_pos (sq_pos_of_ne_zero hb.ne) ha
  have hp' : 0 < -b/a^2 := div_pos (neg_pos.mpr hb) (by positivity)
  obtain ⟨h₁,h₂,h₃⟩ := hbox _ ⟨hp',hp⟩
  have h8 : 0 < (8:ℝ)/(b^2/a) := by positivity
  have h28 : 0 < (28:ℝ)/(b^2/a) := by positivity
  have hl : physicalK a b (8/(b^2/a)) < 0 := by
    rw [physical_scale _ ha hb (hq _ (mul_pos h8 ht)), div_mul_cancel₀ _ ht.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hp' 2)
      (h₁.trans (by norm_num))) (by positivity)
  have hr : 0 < physicalK a b (28/(b^2/a)) := by
    rw [physical_scale _ ha hb (hq _ (mul_pos h28 ht)), div_mul_cancel₀ _ ht.ne']
    exact div_pos (mul_pos (pow_pos hp' 2) (lt_trans (by norm_num) h₃)) (by positivity)
  obtain ⟨z,hz,hzn⟩ :=
    ((eventually_gt_atTop (28/(b^2/a))).and (physical_tail ha hb h hq)).exists
  have hm : AnalyticOnNhd ℝ (fun ε => -physicalK a b ε) (Ioi 0) :=
    fun x hx => (hk x hx).neg
  obtain ⟨y,hy,hs⟩ :=
    bracket_rise hm h28 hz (neg_neg_of_pos hr) (neg_pos.mpr hzn)
  exact ⟨convex_of_leading_det (lt_trans (by norm_num) h₂) (lt_trans (by norm_num) h₃),
         bracket_rise hk h8 ((div_lt_div_iff_of_pos_right ht).mpr (by norm_num)) hl hr,
         y,hy.1,hs⟩

theorem finite_section (ha : 0 < a) (hb : b < 0)
    (h : Data V W (-b/a^2))
    (hq : ∀ η, 0 < η → HasQuadraticSecond (normHeight (-b/a^2) η))
    (hk : AnalyticOnNhd ℝ (physicalK a b) (Ioi 0))
    (weak : ∃ r > 0, ∀ ε ∈ Ioc 0 r, physicalK a b ε < 0) :
    {ε : ℝ | 0 < ε ∧ physicalK a b ε = 0}.Finite := by
  obtain ⟨r,hr,hl⟩ := weak
  obtain ⟨s,hs⟩ := eventually_atTop.1 (physical_tail ha hb h hq)
  exact ZeroCount.finite_positive_zeros hr hk
    (fun ε hε hε' => (hl ε ⟨hε,hε'⟩).ne) (fun ε he _ => (hs ε he).ne)
end Septic.Sector
end
