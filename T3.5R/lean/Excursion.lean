import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped Interval

namespace Rotor.Excursion

/-- Scalar comparison by an integrating factor, with an arbitrary integrable coefficient.
The differential inequality is only assumed almost everywhere. -/
theorem ac_comparison {a b : ℝ} {Z A : ℝ → ℝ}
    (hab : a ≤ b) (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hA : IntervalIntegrable A volume a b)
    (hine : ∀ᵐ t, t ∈ Icc a b → 0 ≤ deriv Z t + A t * Z t)
    (h₀ : 0 ≤ Z a) : 0 ≤ Z b := by
  let I : ℝ → ℝ := fun t => ∫ s in a..t, A s
  let E : ℝ → ℝ := fun t => Real.exp (I t)
  have hI : AbsolutelyContinuousOnInterval I a b :=
    hA.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hI.continuousOn
  have hmap : MapsTo I [[a,b]] (Icc (-C) C) := by
    intro t ht
    exact abs_le.mp (show |I t| ≤ C by simpa only [Real.norm_eq_abs] using hC t ht)
  obtain ⟨_, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval E a b :=
    hL.comp_absolutelyContinuousOnInterval hmap hI
  have hpos (t : ℝ) : 0 < E t := Real.exp_pos _
  have hprod : 0 ≤ E b * Z b - E a * Z a := by
    rw [← hE.integral_deriv_mul_eq_sub hZ]
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hine, hA.ae_hasDerivAt_integral] with t ht hd hs
    have he : deriv E t = E t * A t :=
      (hd (mem_uIcc_of_le hs.1 hs.2) a left_mem_uIcc).exp.deriv
    change 0 ≤ deriv E t * Z t + E t * deriv Z t
    rw [he, mul_assoc, ← mul_add, add_comm (A t * Z t)]
    exact mul_nonneg (hpos t).le (ht hs)
  exact nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg (hpos a).le h₀) (sub_nonneg.mp hprod)) (hpos b)

/-- In the physical time variable, the speed of traversal is at most p + q.
In either comparison it can be taken to be the actual speed, p or q.
The value of the ratio at two simultaneous zeros is 0. -/
theorem factor_integrable {a b : ℝ} {p q r g : ℝ → ℝ}
    (hp : ContinuousOn p [[a,b]]) (hq : ContinuousOn q [[a,b]])
    (hr : ContinuousOn r [[a,b]]) (hg : ContinuousOn g [[a,b]])
    (hclock : ∀ t ∈ [[a,b]], 0 ≤ r t ∧ r t ≤ p t + q t) :
    IntervalIntegrable (fun t => (2 * g t) * (r t / (p t + q t))) volume a b := by
  have hc : ContinuousOn (fun t => 2 * g t) [[a,b]] := continuousOn_const.mul hg
  have hcint : IntervalIntegrable (fun t => 2 * g t) volume a b := hc.intervalIntegrable
  apply hcint.mono_fun
  · have hm {f : ℝ → ℝ} (h : ContinuousOn f [[a,b]]) :
        AEMeasurable f (volume.restrict (Ι a b)) :=
      (h.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc
    exact ((hm hc).mul ((hm hr).div (hm (hp.add hq)))).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_uIoc).mpr
    apply ae_of_all
    intro t ht
    obtain ⟨hr₀, hr₁⟩ := hclock t (uIoc_subset_uIcc ht)
    have hden := hr₀.trans hr₁
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hr₀ hden)]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hr₁ hden)

/-- Pointwise dissipation identity after multiplying the energy derivatives by
the common speed of traversal. No positivity bound away from zero is needed. -/
theorem dissipation {p q r g k u w x : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hle : r ≤ p + q) (hg : g ≤ k) (hu : u ≤ w) :
    0 ≤ 2 * r * (x - g * p - u) - 2 * r * (x - k * q - w) +
        (2 * g) * (r / (p + q)) * (p ^ 2 - q ^ 2) := by
  by_cases hzero : p + q = 0
  · have he : r = 0 := le_antisymm (hle.trans_eq hzero) hr
    simp [he]
  · have he : 2 * r * (x - g * p - u) - 2 * r * (x - k * q - w) +
        (2 * g) * (r / (p + q)) * (p ^ 2 - q ^ 2) =
        2 * r * ((k - g) * q + (w - u)) := by
      field_simp
      ring
    rw [he]
    exact mul_nonneg (mul_nonneg zero_le_two hr)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hg) hq) (sub_nonneg.mpr hu))

set_option maxHeartbeats 750000 in
/-- Compare two squared-speed profiles along the same displacement path.
They may be ordered either way relative to the actual motion.
Only the squared speeds have to be absolutely continuous. -/
theorem ordered_speeds {a b : ℝ} {p q r g k u w x : ℝ → ℝ}
    (hab : a ≤ b)
    (hp : ContinuousOn p [[a,b]]) (hq : ContinuousOn q [[a,b]])
    (hr : ContinuousOn r [[a,b]]) (hg : ContinuousOn g [[a,b]])
    (hn : ∀ t ∈ [[a,b]], 0 ≤ p t ∧ 0 ≤ q t)
    (hclock : ∀ t ∈ [[a,b]], 0 ≤ r t ∧ r t ≤ p t + q t)
    (hP : AbsolutelyContinuousOnInterval (fun t => (p t) ^ 2) a b)
    (hQ : AbsolutelyContinuousOnInterval (fun t => (q t) ^ 2) a b)
    (hlaws : ∀ᵐ t, t ∈ Icc a b → g t ≤ k t ∧ u t ≤ w t)
    (hde : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun s => (p s) ^ 2) (2 * r t * (x t - g t * p t - u t)) t ∧
      HasDerivAt (fun s => (q s) ^ 2) (2 * r t * (x t - k t * q t - w t)) t)
    (h₀ : q a ≤ p a) : q b ≤ p b := by
  obtain ⟨hp₀, hq₀⟩ := hn a left_mem_uIcc
  obtain ⟨hp₁, hq₁⟩ := hn b right_mem_uIcc
  have hineq : ∀ᵐ t, t ∈ Icc a b →
      0 ≤ deriv (fun s => (p s) ^ 2 - (q s) ^ 2) t +
        (2 * g t) * (r t / (p t + q t)) * ((p t) ^ 2 - (q t) ^ 2) := by
    filter_upwards [hlaws, hde] with t hl hd ht
    have hs : t ∈ [[a,b]] := mem_uIcc_of_le ht.1 ht.2
    obtain ⟨hpt,hqt⟩ := hd ht
    rw [(hpt.fun_sub hqt).deriv]
    exact dissipation (p := p t) (x := x t) (hn t hs).2
      (hclock t hs).1 (hclock t hs).2 (hl ht).1 (hl ht).2
  have hfin := ac_comparison hab (hP.fun_sub hQ)
    (factor_integrable hp hq hr hg hclock) hineq
    (sub_nonneg.mpr ((sq_le_sq₀ hq₀ hp₀).mpr h₀))
  exact (sq_le_sq₀ hq₁ hp₁).mp (sub_nonneg.mp hfin)

set_option maxHeartbeats 900000 in
/-- A descending Carathéodory arc has coordinate ξ = -x and speed p = -v.
R is a constant-input reference speed on a closed displacement interval J.
Its square has a one-sided derivative at each endpoint. The two implications
give the lower and upper comparisons on every common finite interval. -/
theorem compare_reference {a b U : ℝ} {ξ p g k u R : ℝ → ℝ} {J : Set ℝ} {K : NNReal}
    (hab : a ≤ b)
    (hξ : AbsolutelyContinuousOnInterval ξ a b)
    (hp : AbsolutelyContinuousOnInterval p a b)
    (hg : ContinuousOn g [[a,b]]) (hk : ContinuousOn k [[a,b]])
    (hn : ∀ t ∈ [[a,b]], 0 ≤ p t)
    (hdyn : ∀ᵐ t, t ∈ Icc a b → HasDerivAt ξ (p t) t ∧
      HasDerivAt p (-ξ t - g t * p t - u t) t)
    (hJ : MapsTo ξ [[a,b]] J)
    (hR : ContinuousOn R J) (hnR : ∀ y ∈ J, 0 ≤ R y)
    (hLip : LipschitzOnWith K (fun y => (R y) ^ 2) J)
    (hSlope : ∀ t ∈ Icc a b, HasDerivWithinAt (fun y => (R y) ^ 2)
      (2 * (-ξ t - k t * R (ξ t) - U)) J (ξ t)) :
    ((∀ᵐ t, t ∈ Icc a b → g t ≤ k t ∧ u t ≤ U) → R (ξ a) ≤ p a → R (ξ b) ≤ p b) ∧
    ((∀ᵐ t, t ∈ Icc a b → k t ≤ g t ∧ U ≤ u t) → p a ≤ R (ξ a) → p b ≤ R (ξ b)) := by
  let q : ℝ → ℝ := fun t => R (ξ t)
  have hq : ContinuousOn q [[a,b]] := hR.comp hξ.continuousOn hJ
  have hnq (t : ℝ) (h : t ∈ [[a,b]]) : 0 ≤ q t := hnR _ (hJ h)
  have hP : AbsolutelyContinuousOnInterval (fun t => (p t)^2) a b := by
    simpa only [pow_two] using hp.fun_mul hp
  have hQ : AbsolutelyContinuousOnInterval (fun t => (q t)^2) a b :=
    hLip.comp_absolutelyContinuousOnInterval hJ hξ
  have hde : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun s => (p s) ^ 2) (2 * p t * (-ξ t - g t * p t - u t)) t ∧
      HasDerivAt (fun s => (q s) ^ 2) (2 * p t * (-ξ t - k t * q t - U)) t := by
    have hne (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]
    filter_upwards [hdyn, hne a, hne b] with t hdt ha hb ht
    obtain ⟨hx, hv⟩ := hdt ht
    have hmem : ∀ᶠ s in nhds t, ξ s ∈ J := by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ha))
        (lt_of_le_of_ne ht.2 hb)] with s hs
      exact hJ (mem_uIcc_of_le hs.1.le hs.2.le)
    constructor
    · simp only [pow_two]
      rw [show 2 * p t * (-ξ t - g t * p t - u t) =
        (-ξ t - g t * p t - u t) * p t + p t * (-ξ t - g t * p t - u t) by ring]
      exact hv.fun_mul hv
    · change HasDerivAt ((fun y => (R y) ^ 2) ∘ ξ)
        (2 * p t * (-ξ t - k t * R (ξ t) - U)) t
      rw [show 2 * p t * (-ξ t - k t * R (ξ t) - U) =
        2 * (-ξ t - k t * R (ξ t) - U) * p t by ring]
      exact (hSlope t ht).comp_hasDerivAt t hx hmem
  constructor
  · intro hl h₀
    exact ordered_speeds (x := fun t => -ξ t) (w := fun _ => U) hab
      hp.continuousOn hq hp.continuousOn hg
      (fun t ht => ⟨hn t ht, hnq t ht⟩)
      (fun t ht => ⟨hn t ht, le_add_of_nonneg_right (hnq t ht)⟩)
      hP hQ hl hde h₀
  · intro hl h₀
    refine ordered_speeds (x := fun t => -ξ t) (u := fun _ => U) hab
      hq hp.continuousOn hp.continuousOn hk
      (fun t ht => ⟨hnq t ht, hn t ht⟩)
      (fun t ht => ⟨hn t ht, le_add_of_nonneg_left (hnq t ht)⟩)
      hQ hP hl ?_ h₀
    filter_upwards [hde] with t ht hs
    exact (ht hs).symm

#print axioms compare_reference

end Rotor.Excursion
