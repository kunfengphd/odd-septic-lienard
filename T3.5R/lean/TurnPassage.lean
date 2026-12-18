import TurnApproach
import TurnScale

/-! An incoming interval with negative drift, a signed turn and a
remaining interval up to the axis. No small entrance value or lower
bound at the exit is imposed. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {δ m M A D q E a b : ℝ} {X g P : ℝ → ℝ}

structure Passage (X g P : ℝ → ℝ) (a b δ m M A D q E : ℝ) : Prop where
  before : a < -δ
  after : δ ≤ b
  cont : ContinuousOn X (Icc a b)
  incoming : X a ≤ A*(-δ-a)
  positive : ∀ x ∈ Ioo a b, 0 < X x
  eqn : ∀ x ∈ Ioo a b, HasDerivAt X (1/X x + E*g x) x
  brake : ∀ x ∈ Ioo a (-δ), g x ≤ -q
  regular : ContinuousOn g (Icc (-δ) δ)
  zero : g 0 = 0
  slope : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ g x ∧
    m ≤ deriv g x ∧ deriv g x ≤ M
  second : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv g) x ∧
    |deriv (deriv g) x| ≤ D
  primitive : ContinuousOn P (Icc 0 b)
  anchor : P 0 = 0
  law : ∀ z ∈ Ioo 0 b, HasDerivAt P (g z) z
  drift : ∀ z ∈ Icc δ b, P δ ≤ P z

namespace Passage

variable (h : Passage X g P a b δ m M A D q E)
include h

theorem prepare (hδ : 0 < δ) (hq : 0 < q) (hE : 0 < E) (hA : 0 ≤ A)
    (hl : 2*A ≤ E*q) : Local X g δ m M (2/q) D E := by
  have hh : -δ < b := (neg_lt_self hδ).trans_le h.after
  have sub : Ioo (-δ) δ ⊆ Ioo a b :=
    fun _ hz => ⟨h.before.trans hz.1,hz.2.trans_le h.after⟩
  have hb := entry_bound (g := g) h.before.le hE hq hA hl
    (h.cont.mono (Icc_subset_Icc le_rfl hh.le)) h.incoming
    (fun z hz => ⟨h.eqn z ⟨hz.1,hz.2.trans hh⟩,h.brake z hz⟩)
  exact ⟨h.cont.mono (Icc_subset_Icc h.before.le h.after),
    ⟨(h.positive _ ⟨h.before,hh⟩).le,hb⟩,fun z hz => h.positive z (sub hz),
    fun z hz => h.eqn z (sub hz),h.regular,h.zero,h.slope,h.second⟩

theorem exit (hδ : 0 < δ) : Exit X P δ b E := by
  have h₁ := h.before.trans (neg_lt_zero.mpr hδ)
  have sub : Ioo δ b ⊆ Ioo a b := fun _ hz => ⟨(h₁.trans hδ).trans hz.1,hz.2⟩
  refine ⟨h.after,h.drift,
    (h.cont.mono (Icc_subset_Icc (h₁.trans hδ).le le_rfl)).sub
      (continuousOn_const.mul (h.primitive.mono (Icc_subset_Icc hδ.le le_rfl))),
    fun z hz => h.positive z (sub hz),?_⟩
  intro z hz
  have hd := (h.eqn z (sub hz)).sub ((h.law z ⟨hδ.trans hz.1,hz.2⟩).const_mul E)
  rw [add_sub_cancel_right] at hd
  exact hd

theorem primitive_eq (hδ : 0 < δ) : (∫ x in 0..δ, g x) = P δ := by
  have hg := h.regular.mono (Icc_subset_Icc (neg_nonpos.mpr hδ.le) le_rfl)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le
    (h.primitive.mono (Icc_subset_Icc le_rfl h.after))
    (fun z hz => h.law z ⟨hz.1,hz.2.trans_le h.after⟩)
    (hg.intervalIntegrable_of_Icc hδ.le)
  rwa [h.anchor,sub_zero] at he

theorem exit_lower (hδ : 0 < δ) (hE : 0 < E) :
    m*δ^2/2*E ≤ X δ := by
  have h₁ := h.before.trans (neg_lt_zero.mpr hδ)
  have hc : Continuous (fun z : ℝ => m*z^2/2*E) := by fun_prop
  have ht : m*δ^2/2*E - X δ ≤ 0 := by
    apply barrier (f := fun z => m*z^2/2*E - X z) hδ.le
      (hc.continuousOn.sub (h.cont.mono (Icc_subset_Icc h₁.le h.after)))
    · simpa using (h.positive 0 ⟨h₁,hδ.trans_le h.after⟩).le
    intro z hz _
    have hs : z ∈ Ioo a b := ⟨h₁.trans hz.1,hz.2.trans_le h.after⟩
    have hi : z ∈ Icc (-δ) δ := ⟨(neg_nonpos.mpr hδ.le).trans hz.1.le,hz.2.le⟩
    obtain ⟨y,hy,_,he⟩ := mean hi hδ h.regular (fun _ hx => (h.slope _ hx).1)
    rw [h.zero,sub_zero] at he
    have hg : m*z ≤ g z := he.symm ▸ mul_le_mul_of_nonneg_right (h.slope y hy).2.1 hz.1.le
    refine ⟨_,(((((hasDerivAt_id' z).pow 2).const_mul m).div_const 2).mul_const E).sub
      (h.eqn z hs),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    linarith only [mul_le_mul_of_nonneg_left hg hE.le,one_div_pos.mpr (h.positive z hs)]
  exact sub_nonpos.mp ht

end Passage
end Rotor.Turn
end
