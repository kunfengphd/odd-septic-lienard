import CaptureScalar

/-! Confinement for arbitrary measurable forces using one outer reference profile.
At a position barrier it suffices to rule out strictly outward velocities.
This also covers a zero velocity at a putative first hit. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {s t l r a b c B : ℝ} {x p u w y f g P : ℝ → ℝ}

theorem Scalar.last (h : Scalar a b c x p u s t) (pt : 0 < p t) :
    ∃ z ∈ Icc s t, (z = s ∨ p z = 0) ∧ 0 ≤ p z ∧ ∀ i ∈ Ioc z t, 0 < p i := by
  by_cases he : ∃ z ∈ Icc s t, p z ≤ 0
  · obtain ⟨z,hz⟩ := (h.pcont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
      isCompact_Icc 0).exists_isGreatest he
    obtain ⟨i, ⟨zi,it⟩,hi⟩ := intermediate_value_Icc hz.1.1.2
      (h.pcont.mono (Icc_subset_Icc hz.1.1.1 le_rfl))
      (show 0 ∈ Icc (p z) (p t) from ⟨hz.1.2,pt.le⟩)
    have iz : i ≤ z := hz.2 ⟨⟨hz.1.1.1.trans zi,it⟩,hi.le⟩
    have ez : p z = 0 := (le_antisymm zi iz) ▸ hi
    refine ⟨z,hz.1.1,Or.inr ez,ez.ge,?_⟩
    rintro j ⟨zj,jt⟩
    exact lt_of_not_ge fun hj => zj.not_ge (hz.2 ⟨⟨hz.1.1.1.trans zj.le,jt⟩,hj⟩)
  push Not at he
  exact ⟨s,left_mem_Icc.mpr h.ord,Or.inl rfl,(he _ (left_mem_Icc.mpr h.ord)).le,
    fun i hi => he i ⟨hi.1.le,hi.2⟩⟩

theorem Scalar.no_start (h : Scalar a b c x p u s t) (box : Box a b c)
    (orient : ∀ z ∈ Icc s t, 0 ≤ p z) (hs : 0.007 ≤ x s) (ps : p s = 0) :
    p t ≤ 0 := by
  apply no_violation h.ord h.acP ps.le
  filter_upwards [h.dyn] with z hz hj hp
  have hl := (h.region orient hs le_rfl hj).1
  obtain ⟨_,hd,hu⟩ := hz hj
  exact ⟨_,hd,by linarith only [hl,(abs_le.mp hu).2,hp,
    mul_le_mul_of_nonneg_right (damp_lower box (x z)) hp]⟩

theorem Scalar.endpoint (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Profile (corner B (-0.01)) P 0.007 l r) (stop : P r = 0)
    (interior : ∀ z ∈ Ioo s t, 0 < p z)
    (orient : ∀ z ∈ Icc s t, 0 ≤ p z)
    (hl : l ≤ x s) (hr : x s < r) (start : p s ≤ P (x s)) : x t ≤ r := by
  by_contra! ht
  obtain ⟨z,⟨sz,zt⟩,hz⟩ := intermediate_value_Icc h.ord h.xcont
    (show r ∈ Icc (x s) (x t) from ⟨hr.le,ht.le⟩)
  have sz' : s < z := sz.lt_of_ne fun e => hr.ne (e.symm ▸ hz)
  have zt' : z < t := zt.lt_of_ne fun e => ht.ne' (e ▸ hz)
  have hp := (h.restrict le_rfl sz zt).upper par H
    (fun i hi => orient i (Icc_subset_Icc le_rfl zt hi)) hl hz.le start
  rw [hz,stop] at hp
  exact hp.not_gt (interior z ⟨sz',zt'⟩)

structure Outer (B : ℝ) (P : ℝ → ℝ) (r : ℝ) : Prop where
  profile : Profile (corner B (-0.01)) P 0.007 (-2.2) r
  above : 0.007 < r
  stop : P r = 0
  below : r < 2.2
  speed : ∀ z ∈ Icc (-2.2) r, P z < 3
  axis : 12.5 < 2 * Real.pi * P 0

theorem Scalar.outbound (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Outer B P r) (base : x s = 0) (kick : p s ≤ P 0)
    (bound : ∀ z ∈ Icc s t, -2.2 ≤ x z) (pt : 0 < p t) :
    x t ≤ r ∧ p t < 3 := by
  obtain ⟨z,hz,hinit,pz,hpos⟩ := h.last pt
  have h' := h.restrict hz.1 hz.2 le_rfl
  have orient : ∀ i ∈ Icc z t, 0 ≤ p i := by
    rintro i ⟨zi,it⟩
    rcases zi.eq_or_lt with rfl | zi
    · exact pz
    exact (hpos i ⟨zi,it⟩).le
  have hs : x z < r ∧ p z ≤ P (x z) := by
    rcases hinit with rfl | he
    · rw [base]
      exact ⟨by linarith [H.above],kick⟩
    have hz' : x z < 0.007 := lt_of_not_ge fun h₀ =>
      pt.not_ge (h'.no_start par.box orient h₀ he)
    have hr := hz'.trans H.above
    exact ⟨hr,he.le.trans (H.profile.nonneg _ ⟨bound z hz,hr.le⟩)⟩
  have ht := h'.endpoint par H.profile H.stop
    (fun i hi => hpos i ⟨hi.1,hi.2.le⟩) orient (bound z hz) hs.1 hs.2
  exact ⟨ht,(h'.upper par H.profile orient (bound z hz) ht hs.2).trans_lt
    (H.speed _ ⟨bound t (right_mem_Icc.mpr h.ord),ht⟩)⟩

theorem Scalar.forward (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Outer B P r) (base : x s = 0) (kick : p s ≤ P 0)
    (bound : ∀ z ∈ Icc s t, -2.2 ≤ x z) : x t < 2.2 ∧ p t < 3 := by
  constructor
  · let m := (r+2.2)/2
    have ht : x t ≤ m := by
      apply Strip.barrier h.ord h.acX (by dsimp [m]; linarith [H.above])
      filter_upwards [h.dyn] with z hz hj hm
      rw [(hz hj).1.deriv]
      by_contra! hh
      have hu := (h.restrict le_rfl hj.1 hj.2).outbound par H base kick
        (fun i hi => bound i (Icc_subset_Icc le_rfl hj.2 hi)) hh
      dsimp [m] at hm
      linarith [hu.1,H.below]
    dsimp [m] at ht
    linarith [H.below]
  · by_cases hp : 0 < p t
    · exact (h.outbound par H base kick bound hp).2
    linarith

end Rotor.Trap
end
