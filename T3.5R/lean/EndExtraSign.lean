import EndExtraVariation

/-! A half-orbit has strictly signed energy variation as soon as its
own terminal ordinate is nonzero. -/
open Set Filter Rotor.AnalyticFlow MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit

variable {μ : Model} {d : ShapeStep} {t p s j l r : ℝ}

theorem decay {f w q : ℝ → ℝ} (hlr : l < r)
    (hf : ContinuousOn f (Icc l r)) (hp : ∀ j ∈ Ioo l r, 0 < q j)
    (hw : ∀ j ∈ Icc l r, HasDerivAt w (f j * w j - q j) j) :
    ∃ F : ℝ → ℝ, StrictAntiOn (fun j => w j * Real.exp (-F j)) (Icc l r) := by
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
  have hc : ContinuousOn w (Icc l r) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  refine ⟨F,strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mul hF.neg.rexp) ?_⟩
  rw [interior_Icc]
  intro t ht
  have h : HasDerivAt (fun y => w y * Real.exp (-F y))
      (-(q t * Real.exp (-F t))) t := by
    convert! (hw t (Ioo_subset_Icc_self ht)).mul (dF t ht).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  change deriv (fun y => w y * Real.exp (-F y)) t < 0
  rw [h.deriv]
  exact neg_neg_of_pos (mul_pos (hp t ht) (Real.exp_pos _))

theorem weighted (ht : 0 < t) (hd : ∀ x > 0, 0 < bump μ d x)
    (h : First μ.tail (z0 (along μ d p) t) s) (hlr : l < r)
    (he : Icc l r = uIcc 0 s) (hx : ∀ j ∈ Ioo l r, 0 < X μ d t j p) :
    ∃ F : ℝ → ℝ, StrictAntiOn (fun j => W μ d t p j * Real.exp (-F j)) (Icc l r) := by
  have ha (j) (hj : j ∈ Icc l r) : available μ.tail (j,z0 (along μ d p) t) := by
    obtain ⟨f,hf⟩ := h.existsPath
    change Segment μ.tail s (z0 (along μ d p) t) f at hf
    exact ⟨_,hf.restrict (he ▸ hj)⟩
  have hc : Continuous (OddRotate.slope (along μ d p)) := by
    have hh := (OddJet.smooth_T (along μ d p).tail).continuous
    unfold OddRotate.slope polynomial OddJet.P
    fun_prop
  have hf : ContinuousOn (fun j => X μ d t j p) (Icc l r) :=
    fun j hj => (OddRotate.solves (μ := along μ d p) (ha j hj)).dx.continuousAt.continuousWithinAt
  exact decay (f := fun j => -OddRotate.slope (along μ d p) (X μ d t j p))
    (q := fun j => X μ d t j p * bump μ d (X μ d t j p))
    hlr (hc.comp_continuousOn hf).neg (fun j hj => mul_pos (hx j hj) (hd _ (hx j hj)))
    (fun _ hj => determinant ht (ha _ hj))

theorem upper_deriv (ht : 0 < t) (hd : ∀ x > 0, 0 < bump μ d x)
    (h : Hit μ.tail (-1) (coord μ d t p)) :
    0 < deriv (half μ d t (-1)) p := by
  obtain ⟨s,u,hs,h⟩ := h
  have hl : s < 0 := by simpa using hs
  have hh : First μ.tail (z0 (along μ d p) t) s := (physical_iff.mp h).1
  have hx : ∀ j ∈ Ioo s 0, 0 < X μ d t j p := by
    intro j hj
    have hi := hh.positive (j/s) ⟨div_nonneg_of_nonpos hj.2.le hl.le,
      (div_lt_iff_of_neg hl).mpr (by simpa using hj.1)⟩
    rw [div_mul_cancel₀ _ hl.ne] at hi
    exact hi
  obtain ⟨F,hF⟩ := weighted ht hd hh hl (uIcc_of_ge hl.le).symm hx
  have he := hF (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
  simp only [W_zero,zero_mul] at he
  rw [(end_energy (μ := μ) (d := d) (p := p) ht h hs).deriv]
  exact pos_of_mul_pos_left he (Real.exp_pos _).le

theorem lower_deriv (ht : 0 < t) (hd : ∀ x > 0, 0 < bump μ d x)
    (h : Hit μ.tail 1 (coord μ d t p)) :
    deriv (half μ d t 1) p < 0 := by
  obtain ⟨s,u,hs,h⟩ := h
  have hr : 0 < s := by simpa using hs
  have hh : First μ.tail (z0 (along μ d p) t) s := (physical_iff.mp h).1
  have hx : ∀ j ∈ Ioo 0 s, 0 < X μ d t j p := by
    intro j hj
    have hi := hh.positive (j/s) ⟨div_nonneg hj.1.le hr.le,
      (div_lt_iff₀ hr).mpr (by simpa using hj.2)⟩
    rw [div_mul_cancel₀ _ hr.ne'] at hi
    exact hi
  obtain ⟨F,hF⟩ := weighted ht hd hh hr (uIcc_of_le hr.le).symm hx
  have he := hF (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  simp only [W_zero,zero_mul] at he
  rw [(end_energy (μ := μ) (d := d) (p := p) ht h hs).deriv]
  exact neg_of_mul_neg_left he (Real.exp_pos _).le

end Rotor.EndTrace
end
