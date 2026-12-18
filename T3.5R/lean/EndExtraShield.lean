import EndExtraTrace

/-! Endpoint compactness without any sign condition on the gap. If both
axis ordinates stay away from zero, both half-orbits miss a common ball.
This uses only a uniform bound on the primitive near the origin. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit DGlobal

variable {μ : Model} {b d l r s t : ℝ} {x y : ℝ → ℝ}

theorem energy_up (h : ∀ j ∈ Icc l r, SolvesAt μ x y j)
    (hx : ∀ j ∈ Ioo l r, 0 < x j) (hf : ∀ j ∈ Ioo l r, force μ (x j) ≤ b) :
    MonotoneOn (fun j => x j ^ 2 + (y j - b) ^ 2) (Icc l r) := by
  have H (j : ℝ) (hj : j ∈ Icc l r) := ((h j hj).dx.pow 2).fun_add
    (((h j hj).dy.sub_const b).pow 2)
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    (fun _ hj => (H _ hj).continuousAt.continuousWithinAt)
  · exact fun _ hj => (H _ (interior_subset hj)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro j hj
  change 0 ≤ deriv (fun u => x u ^ 2 + (y u - b) ^ 2) j
  have h' := (H j (Ioo_subset_Icc_self hj)).deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at h'
  rw [h']
  nlinarith only [mul_nonneg (hx j hj).le (sub_nonneg.mpr (hf j hj))]

theorem away {X Y p : ℝ} (hb : 0 < b) (hx : 0 ≤ X) (hp : 4*b ≤ |p|)
    (he : (p-b)^2 ≤ X^2+(Y-b)^2) : b ≤ X + |Y| := by
  by_contra! h
  have hx' : X < b := by linarith [abs_nonneg Y]
  have hy' : |Y| < b := by linarith
  have hy : (Y-b)^2 < (2*b)^2 := by nlinarith [(abs_lt.mp hy').1,(abs_lt.mp hy').2]
  have hq : (3*b)^2 ≤ (p-b)^2 := by
    rcases le_abs.mp hp with h'|h' <;> nlinarith
  nlinarith

theorem shield (e : Excursion μ t x y l r) (hb : 0 < b)
    (hf : ∀ z ∈ Ioo 0 d, |force μ z| < b)
    (hl : 4*b ≤ |y l|) (hr : 4*b ≤ |y r|) (hs : s ∈ Ioo l r) :
    min d b ≤ x s + |y s| := by
  have hx := e.positive s hs
  rcases le_or_gt d (x s) with h|h
  · exact ((min_le_left _ _).trans h).trans (le_add_of_nonneg_right (abs_nonneg _))
  apply (min_le_right _ _).trans
  rcases le_total s 0 with hj|hj
  · have H := energy_up (μ := μ) (b := b) (l := l) (r := s)
      (fun j h' => e.ode j ⟨h'.1,h'.2.trans hs.2.le⟩)
      (fun j h' => e.positive j ⟨h'.1,h'.2.trans hs.2⟩)
      (fun j h' => (abs_lt.mp (hf _ ⟨e.positive j ⟨h'.1,h'.2.trans hs.2⟩,
        (e.monotone_parts.1 ⟨h'.1.le,h'.2.le.trans hj⟩ ⟨hs.1.le,hj⟩ h'.2).trans h⟩)).2.le)
    have H' := H (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1.le
    simp only [e.start,zero_pow (by decide : 2 ≠ 0),zero_add] at H'
    exact away hb hx.le hl H'
  have H := energy_down (μ := μ) (k := b) (l := s) (r := r)
    (fun j h' => e.ode j ⟨hs.1.le.trans h'.1,h'.2⟩)
    (fun j h' => e.positive j ⟨hs.1.trans h'.1,h'.2⟩)
    (fun j h' => by
      have hz := (abs_lt.mp (hf _ ⟨e.positive j ⟨hs.1.trans h'.1,h'.2⟩,
        (e.monotone_parts.2 ⟨hj,hs.2.le⟩ ⟨hj.trans h'.1.le,h'.2.le⟩ h'.1).trans h⟩)).1
      linarith)
  have H' := H (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2.le
  simp only [e.finish,zero_pow (by decide : 2 ≠ 0),zero_add] at H'
  have ha : 4*b ≤ |-y r| := by rwa [abs_neg]
  have hw := away (Y := -y s) hb hx.le ha (by nlinarith)
  rwa [abs_neg] at hw

theorem separated_both (h : live μ t) (hb : 0 < b)
    (hf : ∀ z ∈ Ioo 0 d, |force μ z| < b)
    (hl : 4*b ≤ |trace μ.tail (-1) (knobs μ,t)|)
    (hr : 4*b ≤ |trace μ.tail 1 (knobs μ,t)|) : separated μ.tail (min d b) (z0 μ t) := by
  obtain ⟨h₁,h₂⟩ := (both (p := (knobs μ,t)) h.hits.1).mp h
  rw [trace,ite_eq_left h₁] at hl
  rw [trace,ite_eq_left h₂] at hr
  intro s hs
  have e := h.excursion
  have hm : s ∈ Ioo (L μ t) (R μ t) := by
    constructor
    · by_contra! ht
      exact (hs (L μ t) (by rw [uIcc_of_ge (ht.trans e.left.le)]; exact ⟨ht,e.left.le⟩)).ne'
        e.start
    by_contra! ht
    exact (hs (R μ t) (by rw [uIcc_of_le (e.right.le.trans ht)]; exact ⟨e.right.le,ht⟩)).ne'
      e.finish
  exact shield e hb hf hl hr hm

end Rotor.EndTrace
end
