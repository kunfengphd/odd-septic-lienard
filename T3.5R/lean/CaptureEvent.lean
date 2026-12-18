import CaptureRest

/-! Existence of the next event, including when the initial state is at rest.
There is no requirement that all subsequent turns form a discrete set. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap

variable {s t T l r a b c B : ℝ} {x p u : ℝ → ℝ}

theorem first_after {J : ℝ → ℝ} (hc : ContinuousOn J (Icc s T))
    (hs : 0 ≤ J s)
    (near : ∃ i ∈ Ioc s T, ∀ j ∈ Ioc s i, 0 < J j)
    (hit : ∃ j ∈ Ioc s T, J j ≤ 0) :
    ∃ j ∈ Ioc s T, J j = 0 ∧ (∀ z ∈ Ioo s j, 0 < J z) ∧ (∀ z ∈ Icc s j, 0 ≤ J z) := by
  obtain ⟨i,⟨si,it⟩,hi⟩ := near
  obtain ⟨u,⟨su,ut⟩,hu⟩ := hit
  have iu : i ≤ u := le_of_not_gt fun h => hu.not_gt (hi u ⟨su,h.le⟩)
  have hci := hc.mono (Icc_subset_Icc si.le (le_refl T))
  obtain ⟨j,hj⟩ := (hci.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc 0).exists_isLeast ⟨u,⟨iu,ut⟩,hu⟩
  obtain ⟨ij,jt⟩ := hj.1.1
  obtain ⟨k,⟨ik,kj⟩,hk⟩ := intermediate_value_Icc' ij (hci.mono (Icc_subset_Icc le_rfl jt))
    (show 0 ∈ Icc (J j) (J i) from ⟨hj.1.2,(hi _ ⟨si,le_rfl⟩).le⟩)
  have jk : j ≤ k := hj.2 ⟨⟨ik,kj.trans jt⟩,hk.le⟩
  have hzero : J j = 0 := (le_antisymm jk kj) ▸ hk
  have pos : ∀ z ∈ Ioo s j, 0 < J z := by
    rintro z ⟨sz,zj⟩
    rcases le_total z i with zi | iz
    · exact hi z ⟨sz,zi⟩
    exact lt_of_not_ge fun h => zj.not_ge (hj.2 ⟨⟨iz,zj.le.trans jt⟩,h⟩)
  refine ⟨j,⟨si.trans_le ij,jt⟩,hzero,pos,?_⟩
  rintro z ⟨sz,zj⟩
  rcases sz.eq_or_lt with rfl | sz
  · exact hs
  rcases zj.eq_or_lt with rfl | zj
  · exact hzero.ge
  exact (pos z ⟨sz,zj⟩).le

def progress (x p : ℝ → ℝ) (z : ℝ) := min (p z) (x z^2 + p z^2 - 0.23)

theorem Scalar.near_start (h : Scalar a b c x p u s T) (st : s < T)
    (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s)
    (init : 0.23 < x s^2 + p s^2) :
    ∃ i ∈ Ioc s T, ∀ j ∈ Ioc s i, 0 < progress x p j := by
  obtain ⟨k,⟨sk,kt⟩,hk⟩ := h.depart st start
  have hc := (h.xcont.pow 2).add (h.pcont.pow 2)
  obtain ⟨e,he,hd⟩ := Metric.continuousWithinAt_iff.mp
    (hc s (left_mem_Icc.mpr st.le)) _ (sub_pos.mpr init)
  refine ⟨min k (s+e/2),⟨lt_min sk (by linarith),(min_le_left _ _).trans kt⟩,?_⟩
  rintro z ⟨sz,zi⟩
  obtain ⟨zk,zh⟩ := le_min_iff.mp zi
  have hd' := hd (show z ∈ Icc s T from ⟨sz.le,zk.trans kt⟩)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hd'
  simp only [Pi.add_apply,Pi.pow_apply] at hd'
  exact lt_min (hk _ ⟨sz,zk⟩) (by linarith [hd'.1])

theorem Scalar.clock (h : Scalar a b c x p u s t) (box : Box a b c)
    (band : ∀ z ∈ Icc s t, |x z| ≤ 2.2)
    (pre : ∀ z ∈ Icc s t, 0 ≤ progress x p z) : t-s ≤ 35.2 := by
  apply flight (g := fun z => damp a b c (x z)) (u := u) h.ord h.acX h.acP
  · intro z hz
    obtain ⟨hp,he⟩ := le_min_iff.mp (pre _ hz)
    exact ⟨band z hz,hp,by linarith⟩
  filter_upwards [h.dyn] with z hz hj
  obtain ⟨hx,hp,hu⟩ := hz hj
  exact ⟨hx,hp,damping_uniform box (band _ hj),hu⟩

structure Excursion (x p : ℝ → ℝ) (s t : ℝ) : Prop where
  strict : s < t
  time : t-s ≤ 35.2
  leg : Leg x p s t
  orient : ∀ z ∈ Icc s t, 0 ≤ p z
  interior : ∀ z ∈ Ioo s t, 0 < p z
  event : x t^2 + p t^2 ≤ 0.23 ∨ p t = 0

theorem Scalar.next (h : Scalar a b c x p u s (s+36)) (box : Box a b c)
    (band : ∀ z ∈ Icc s (s+36), |x z| ≤ 2.2 ∧ |p z| ≤ 3)
    (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s)
    (init : 0.23 < x s^2 + p s^2) :
    ∃ t ≤ s+36, Excursion x p s t := by
  have hc : ContinuousOn (progress x p) (Icc s (s+36)) := by
    have hx := h.xcont
    have hp := h.pcont
    unfold progress
    fun_prop
  have hs : 0 ≤ progress x p s := by
    exact le_min (start.elim (fun he => he.2.ge) (fun he => he.le)) (sub_nonneg.mpr init.le)
  have near := h.near_start (by linarith) start init
  have hit : ∃ j ∈ Ioc s (s+36), progress x p j ≤ 0 := by
    by_contra! bad
    have hc' := h.clock box (fun z hz => (band z hz).1) (by
      rintro z ⟨sz,zt⟩
      rcases sz.eq_or_lt with rfl | sz
      · exact hs
      exact (bad z ⟨sz,zt⟩).le)
    linarith
  obtain ⟨t,⟨st,tt⟩,ht,hi,hp⟩ := first_after hc hs near hit
  have bound := fun z (hz : z ∈ Icc s t) => band z (Icc_subset_Icc le_rfl tt hz)
  have orient := fun z (hz : z ∈ Icc s t) => (le_min_iff.mp (hp z hz)).1
  refine ⟨t,tt,st,(h.restrict le_rfl st.le tt).clock box (fun z hz => (bound z hz).1) hp,
    ⟨st.le,?_,Or.inl orient⟩,orient,fun z hz => (lt_min_iff.mp (hi z hz)).1,?_⟩
  · intro z hz
    exact ⟨(bound z hz).1,(bound z hz).2,by linarith [(le_min_iff.mp (hp z hz)).2]⟩
  rcases min_le_iff.mp ht.le with h₁|h₂
  · exact Or.inr (le_antisymm h₁ (orient t (right_mem_Icc.mpr st.le)))
  exact Or.inl (by linarith)

end Rotor.Trap
end
