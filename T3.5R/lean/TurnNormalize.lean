import TurnScale

/-! Direct construction of a normalized arc from the physical equation. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {δ m M K D κ E ρ B R : ℝ} {X g : ℝ → ℝ}

theorem Local.normalize (h : Local X g δ m M K D E)
    (hδ : 0 < δ) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : ρ^3 = κ*E)
    (hr : 1 ≤ δ*ρ^2) (hB : 1 ≤ B)
    (hm : 1/B ≤ m/κ) (hM : M/κ ≤ B) (hK : K*δ*κ ≤ B) :
    Arc (variableX ρ X) (variableG ρ κ g) (variableP ρ E g) (δ*ρ^2) B := by
  have hs' : E = ρ^3/κ := by rw [hs,mul_div_cancel_left₀ _ hκ.ne']
  have hp := sq_pos_of_pos hρ
  have hB' := zero_lt_one.trans_le hB
  have hg : ContinuousOn g (Icc 0 δ) :=
    h.regular.mono (Icc_subset_Icc (neg_nonpos.mpr hδ.le) le_rfl)
  have hq : Continuous (fun z : ℝ => z/ρ^2) := by fun_prop
  have hspos (z : ℝ) (hz : z ∈ Ioo 0 (δ*ρ^2)) : z/ρ^2 ∈ Ioo 0 δ :=
    ⟨div_pos hz.1 hp,(div_lt_iff₀ hp).mpr hz.2⟩
  have h₁ (z : ℝ) (hz : z ∈ Ioo (-(δ*ρ^2)) 0) : z ∈ Icc (-(δ*ρ^2)) (δ*ρ^2) :=
    ⟨hz.1.le,hz.2.le.trans (by positivity)⟩
  refine ⟨hr,hB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact continuousOn_const.mul
      (h.cont.comp hq.continuousOn (fun _ hz => rescale_closed hρ hz))
  · have hP : ContinuousOn (fun u => ∫ x in 0..u, g x) (Icc 0 δ) := by
      rw [← uIcc_of_le hδ.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        (hg.intervalIntegrable_of_Icc hδ.le) left_mem_uIcc
    exact continuousOn_const.mul
      (hP.comp hq.continuousOn (fun _ hz =>
        ⟨div_nonneg hz.1 hp.le,(div_le_iff₀ hp).mpr hz.2⟩))
  · rw [variableX,neg_div,mul_div_cancel_right₀ _ hp.ne']
    refine ⟨mul_nonneg hρ.le h.entry.1, (mul_le_mul_of_nonneg_left h.entry.2 hρ.le).trans ?_⟩
    rw [le_div_iff₀ (by positivity)]
    convert! hK using 1
    rw [hs']
    field_simp
  · intro z hz
    exact mul_pos hρ (h.positive _ (rescale_open hρ hz))
  · intro z hz
    have hd := h.eqn _ (rescale_open hρ hz)
    have hX := h.positive _ (rescale_open hρ hz)
    convert! (hd.comp z ((hasDerivAt_id' z).div_const (ρ^2))).const_mul ρ using 1
    unfold variableX variableG
    rw [hs']
    field_simp
  · simp [variableP]
  · intro z hz
    have ht := hspos z hz
    have hd : HasDerivAt (fun u => ∫ x in 0..u, g x) (g (z/ρ^2)) (z/ρ^2) := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht
      · exact hg.continuousAt (Icc_mem_nhds ht.1 ht.2)
    convert! (hd.comp z ((hasDerivAt_id' z).div_const (ρ^2))).const_mul (ρ*E) using 1
    unfold variableG
    rw [hs']
    field_simp
  · intro z hz
    obtain ⟨y,hy,_,he⟩ := h.sample hρ hδ (h₁ z hz) κ
    rw [he,show z/B = 1/B*z by ring]
    exact mul_le_mul_of_nonpos_right
      (hm.trans (div_le_div_of_nonneg_right (h.slope y hy).2.1 hκ.le)) hz.2.le
  · intro z hz
    have hi := h₁ z ⟨(neg_le_neg hr).trans_lt hz.1,hz.2⟩
    obtain ⟨y,hy,_,he⟩ := h.sample hρ hδ hi κ
    rw [he]
    have hf := (div_le_div_of_nonneg_right (h.slope y hy).2.2 hκ.le).trans hM
    exact (show -B ≤ B*z by nlinarith [hz.1]).trans (mul_le_mul_of_nonpos_right hf hz.2.le)
  intro z hz
  have hi : z ∈ Icc (-(δ*ρ^2)) (δ*ρ^2) := ⟨(by linarith [hz.1]),hz.2.le⟩
  obtain ⟨y,hy,_,he⟩ := h.sample hρ hδ hi κ
  rw [he,show z/B = 1/B*z by ring]
  exact mul_le_mul_of_nonneg_right
    (hm.trans (div_le_div_of_nonneg_right (h.slope y hy).2.1 hκ.le)) hz.1.le

end Rotor.Turn
end
