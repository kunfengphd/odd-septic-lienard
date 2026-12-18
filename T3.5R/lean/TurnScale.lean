import TurnBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scaling the physical layer. Both independent and dependent variables
absorb the limiting curvature κ. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {δ m M K D κ E ρ B R : ℝ} {X g : ℝ → ℝ}

structure Local (X g : ℝ → ℝ) (δ m M K D E : ℝ) : Prop where
  cont : ContinuousOn X (Icc (-δ) δ)
  entry : 0 ≤ X (-δ) ∧ X (-δ) ≤ K/E
  positive : ∀ x ∈ Ioo (-δ) δ, 0 < X x
  eqn : ∀ x ∈ Ioo (-δ) δ, HasDerivAt X (1/X x + E*g x) x
  regular : ContinuousOn g (Icc (-δ) δ)
  zero : g 0 = 0
  slope : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ g x ∧
    m ≤ deriv g x ∧ deriv g x ≤ M
  second : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv g) x ∧
    |deriv (deriv g) x| ≤ D

theorem mean {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-δ) δ) (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc (-δ) δ))
    (hd : ∀ z ∈ Ioo (-δ) δ, DifferentiableAt ℝ f z) :
    ∃ y ∈ Ioo (-δ) δ, |y| ≤ |x| ∧ f x - f 0 = deriv f y * x := by
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hn
      (hc.mono (Icc_subset_Icc hx.1 hδ.le))
      (fun z hz => (hd z ⟨hx.1.trans_lt hz.1,hz.2.trans hδ⟩).differentiableWithinAt)
    refine ⟨y,⟨hx.1.trans_lt hy.1,hy.2.trans hδ⟩,?_,?_⟩
    · rw [abs_of_neg hy.2,abs_of_neg hn]
      exact neg_le_neg hy.1.le
    · linarith only [(eq_div_iff (sub_ne_zero.mpr hn.ne')).mp he]
  · exact ⟨0,⟨neg_lt_zero.mpr hδ,hδ⟩,le_rfl,by simp⟩
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hp
    (hc.mono (Icc_subset_Icc (neg_nonpos.mpr hδ.le) hx.2))
    (fun z hz => (hd z ⟨(neg_lt_zero.mpr hδ).trans hz.1,hz.2.trans_le hx.2⟩).differentiableWithinAt)
  refine ⟨y,⟨(neg_lt_zero.mpr hδ).trans hy.1,hy.2.trans_le hx.2⟩,?_,?_⟩
  · rw [abs_of_pos hy.1,abs_of_pos hp]
    exact hy.2.le
  · linarith only [(eq_div_iff (sub_ne_zero.mpr hp.ne')).mp he]

def variableX (ρ : ℝ) (X : ℝ → ℝ) (z : ℝ) := ρ*X (z/ρ^2)
def variableG (ρ κ : ℝ) (g : ℝ → ℝ) (z : ℝ) := ρ^2/κ*g (z/ρ^2)
def variableP (ρ E : ℝ) (g : ℝ → ℝ) (z : ℝ) := ρ*E*(∫ x in 0..(z/ρ^2), g x)

theorem rescale_closed (hρ : 0 < ρ) {z : ℝ}
    (hz : z ∈ Icc (-(δ*ρ^2)) (δ*ρ^2)) : z/ρ^2 ∈ Icc (-δ) δ :=
  ⟨(le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by rw [neg_mul]; exact hz.1),
   (div_le_iff₀ (sq_pos_of_pos hρ)).mpr hz.2⟩

theorem rescale_open (hρ : 0 < ρ) {z : ℝ}
    (hz : z ∈ Ioo (-(δ*ρ^2)) (δ*ρ^2)) : z/ρ^2 ∈ Ioo (-δ) δ :=
  ⟨(lt_div_iff₀ (sq_pos_of_pos hρ)).mpr (by rw [neg_mul]; exact hz.1),
   (div_lt_iff₀ (sq_pos_of_pos hρ)).mpr hz.2⟩

namespace Local

variable (h : Local X g δ m M K D E)
include h

theorem sample (hρ : 0 < ρ) (hδ : 0 < δ) {z : ℝ}
    (hz : z ∈ Icc (-(δ*ρ^2)) (δ*ρ^2)) (κ : ℝ) :
    ∃ y ∈ Ioo (-δ) δ, |y| ≤ |z|/ρ^2 ∧ variableG ρ κ g z = deriv g y / κ * z := by
  obtain ⟨y,hy,ha,he⟩ := mean (rescale_closed hρ hz) hδ h.regular (fun x hx => (h.slope x hx).1)
  rw [h.zero,sub_zero] at he
  rw [abs_div,abs_of_nonneg (sq_nonneg ρ)] at ha
  refine ⟨y,hy,ha,?_⟩
  rw [variableG,he]
  field_simp

theorem slope_loss (hδ : 0 < δ) {y : ℝ} (hy : y ∈ Ioo (-δ) δ) :
    |deriv g y - deriv g 0| ≤ D * |y| := by
  let d := (|y|+δ)/2
  have hy' := abs_lt.mpr hy
  have hd : 0 < d := by unfold d; positivity
  have hy₁ : |y| < d := by unfold d; linarith
  have hd₁ : d < δ := by unfold d; linarith
  have hi : Icc (-d) d ⊆ Ioo (-δ) δ :=
    fun _ hz => ⟨(neg_lt_neg hd₁).trans_le hz.1,hz.2.trans_lt hd₁⟩
  obtain ⟨w,hw,_,he⟩ := mean (f := deriv g) (abs_le.mp hy₁.le) hd
    (fun z hz => (h.second z (hi hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (h.second z (hi (Ioo_subset_Icc_self hz))).1)
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right (h.second w (hi (Ioo_subset_Icc_self hw))).2 (abs_nonneg _)

end Local
end Rotor.Turn
end
