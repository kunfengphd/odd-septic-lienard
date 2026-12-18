import OddPhase

/-! The determinant of a parameter variation on a right-hand excursion.
The integrating factor is anchored at the left endpoint, so continuity
of the coefficient is needed only on the closed excursion interval. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.OddRotate

theorem split_sign {x f W : ℝ → ℝ} {l r ε : ℝ} (hl : l < 0) (hr : 0 < r)
    (he : 0 < ε) (hp : ∀ j ∈ Ioo l r, 0 < x j) (hf : ContinuousOn f (Icc l r))
    (hz : W 0 = 0) (hw : ∀ j ∈ Icc l r,
      HasDerivAt W (f j * W j - ε * (x j)^2) j) : 0 < W l ∧ W r < 0 := by
  have hlr := hl.trans hr
  let F (t : ℝ) := ∫ s in l..t, f s
  have hF : ContinuousOn F (Icc l r) := by
    rw [← uIcc_of_le hlr.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc hlr.le) left_mem_uIcc
  have dF (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt F (f t) t := by
    refine intervalIntegral.integral_hasDerivAt_right (a := l) (b := t) (f := f) ?_ ?_ ?_
    · exact (hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hW : ContinuousOn W (Icc l r) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hm : StrictAntiOn (fun t => W t * Real.exp (-F t)) (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hW.mul hF.neg.rexp)
    rw [interior_Icc]
    intro t ht
    have h : HasDerivAt (fun y => W y * Real.exp (-F y))
        (-(ε * (x t)^2 * Real.exp (-F t))) t := by
      convert! (hw t (Ioo_subset_Icc_self ht)).mul (dF t ht).neg.exp using 1
      simp only [Pi.neg_apply]
      ring
    change deriv (fun y => W y * Real.exp (-F y)) t < 0
    rw [h.deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos he (pow_pos (hp t ht) 2)) (Real.exp_pos _))
  have h0 : (0:ℝ) ∈ Icc l r := ⟨hl.le,hr.le⟩
  have hL := hm (left_mem_Icc.mpr hlr.le) h0 hl
  have hR := hm h0 (right_mem_Icc.mpr hlr.le) hr
  simp only [hz,zero_mul] at hL hR
  exact ⟨pos_of_mul_pos_left hL (Real.exp_pos _).le,
    neg_of_mul_neg_left hR (Real.exp_pos _).le⟩
end Rotor.OddRotate
end
