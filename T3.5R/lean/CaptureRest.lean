import CaptureScalar

/-! A measurable bounded forcing need not have point values at turning times.
The signs at rest follow from a uniform inequality in a relative
neighbourhood and absolute continuity. -/
open Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {s t z l r a b c : ℝ} {x p u : ℝ → ℝ}

theorem Scalar.accel (h : Scalar a b c x p u s t) (hz : z ∈ Icc s t)
    (neg : x z < -0.007) (rest : p z = 0) :
    ∃ δ > 0, ∀ i j, s ≤ i → i < j → j ≤ t → z-δ ≤ i → j ≤ z+δ → p i < p j := by
  let A := fun k => -x k - damp a b c (x k)*p k
  have hc : ContinuousOn A (Icc s t) := by
    have hx := h.xcont
    have hp := h.pcont
    unfold A damp
    fun_prop
  let d := (-x z-0.007)/2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨e,he,het⟩ := Metric.continuousWithinAt_iff.mp (hc z hz) d hd
  refine ⟨e/2,by positivity,?_⟩
  intro i j si ij jt left right
  have hi : AbsolutelyContinuousOnInterval (fun k : ℝ => k) i j :=
    contDiffOn_id.absolutelyContinuousOnInterval
  let F := fun k => d*k-p k
  have hF : AbsolutelyContinuousOnInterval F i j :=
    (hi.const_mul d).sub (h.restrict si ij.le jt).acP
  have hh : F j ≤ F i := by
    apply Strip.barrier ij.le hF le_rfl
    filter_upwards [h.dyn] with k hk hkj _
    have hkt := Icc_subset_Icc si jt hkj
    have ha := het hkt (by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hkj.1,hkj.2])
    rw [Real.dist_eq,abs_lt] at ha
    simp only [A,rest,mul_zero,sub_zero,d] at ha
    obtain ⟨_,hp,hu⟩ := hk hkt
    have hD : HasDerivAt F (d*1-(-x k-damp a b c (x k)*p k+u k)) k :=
      ((hasDerivAt_id' k).const_mul d).sub hp
    rw [hD.deriv]
    dsimp [d]
    linarith only [ha.1,(abs_le.mp hu).1]
  dsimp [F] at hh
  linarith only [hh,mul_lt_mul_of_pos_left ij hd]

theorem Scalar.depart (h : Scalar a b c x p u s t) (st : s < t)
    (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s) :
    ∃ i ∈ Ioc s t, ∀ j ∈ Ioc s i, 0 < p j := by
  rcases start with ⟨neg,rest⟩ | pos
  · obtain ⟨δ,hd,hacc⟩ := h.accel (left_mem_Icc.mpr h.ord) neg rest
    refine ⟨min t (s+δ),⟨lt_min st (by linarith),min_le_left _ _⟩,?_⟩
    rintro j ⟨sj,ji⟩
    obtain ⟨jt,jh⟩ := le_min_iff.mp ji
    exact rest ▸ hacc s j le_rfl sj jt (by linarith) jh
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp
    (h.pcont s (left_mem_Icc.mpr h.ord)) _ pos
  refine ⟨min t (s+δ/2),⟨lt_min st (by linarith),min_le_left _ _⟩,?_⟩
  rintro j ⟨sj,ji⟩
  obtain ⟨jt,jh⟩ := le_min_iff.mp ji
  have hp := hδ (show j ∈ Icc s t from ⟨sj.le,jt⟩) (by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hp
  linarith

theorem Scalar.rest_bound (h : Scalar a b c x p u s t) (st : s < t)
    (orient : ∀ z ∈ Icc s t, 0 ≤ p z) (rest : p t = 0) : -0.007 ≤ x t := by
  by_contra! neg
  obtain ⟨δ,hd,hacc⟩ := h.accel (right_mem_Icc.mpr h.ord) neg rest
  have hm := hacc (max s (t-δ)) t (le_max_left _ _) (max_lt st (by linarith))
    le_rfl (le_max_right _ _) (by linarith)
  exact (orient _ ⟨le_max_left _ _, (max_le h.ord (by linarith))⟩).not_gt
    (hm.trans_eq rest)

end Rotor.Trap
end
