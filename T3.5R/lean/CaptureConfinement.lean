import CaptureGlobal
import CaptureBound

/-! A single outer reference arc suffices for the full, coupled trajectory.
All times are dimensionless except in the physical impact condition. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap

variable {s t r a b c B : ℝ} {x p w y f g P : ℝ → ℝ}

theorem physical_order {v V d : ℝ} (hk : 2*Real.pi*|v| ≤ d) (hV : d < 2*Real.pi*V) :
    |v| < V := lt_of_mul_lt_mul_left (hk.trans_lt hV) (by positivity)

theorem Outer.initial (H : Outer B P r) {v : ℝ} (hk : 2*Real.pi*|v| ≤ 12.05) :
    |v| < P 0 ∧ |v| < 3 := by
  have ha := physical_order (hk.trans (by norm_num : (12.05:ℝ) ≤ 12.5)) H.axis
  exact ⟨ha,ha.trans (H.speed _ ⟨by norm_num,by linarith [H.above]⟩)⟩

theorem System.enclosed (h : System a b c x p w y f g 0 t) (par : Calibration a b c B)
    (H : Outer B P r) (base : x 0 = 0) (hw : w 0 = 0) (hy : y 0 = 0)
    (kick : 2*Real.pi*|p 0| ≤ 12.05) : |x t| < 2.2 ∧ |p t| < 3 := by
  obtain ⟨hk,hp⟩ := H.initial kick
  let R := fun z => max (|x z|-2.2) (|p z|-3)
  have hc : ContinuousOn R (Icc 0 t) := by
    rw [← uIcc_of_le h.ord]
    have hx := h.acX.continuousOn
    have hp := h.acV.continuousOn
    unfold R
    fun_prop
  suffices hR : R t < 0 by simpa only [R,max_lt_iff,sub_neg] using hR
  by_contra! bad
  obtain ⟨z,hz⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc 0).exists_isLeast ⟨t, ⟨h.ord,le_rfl⟩, bad⟩
  obtain ⟨oz,zt⟩ := hz.1.1
  have h₀ : R 0 < 0 := by
    simp only [R,base,abs_zero,max_lt_iff,sub_neg]
    exact ⟨by norm_num,hp⟩
  obtain ⟨i,⟨oi,iz⟩,hi⟩ := intermediate_value_Icc oz (hc.mono (Icc_subset_Icc le_rfl zt))
    (show 0 ∈ Icc (R 0) (R z) from ⟨h₀.le,hz.1.2⟩)
  have zi : z ≤ i := hz.2 ⟨⟨oi,iz.trans zt⟩,hi.ge⟩
  have rz : R z = 0 := (le_antisymm zi iz) ▸ hi
  have pre : ∀ j ∈ Icc 0 z, |x j| ≤ 2.2 ∧ |p j| ≤ 3 := by
    rintro j ⟨oj,jz⟩
    have hj : R j ≤ 0 := by
      rcases jz.eq_or_lt with rfl | hj
      · exact rz.le
      exact (lt_of_not_ge fun hh => hj.not_ge (hz.2 ⟨⟨oj,jz.trans zt⟩,hh⟩)).le
    simpa only [R,max_le_iff,sub_nonpos] using hj
  have hs := (h.restrict le_rfl oz zt).reduce (by norm_num [auxE,hw,hy])
    (fun j hj => (pre j hj).2)
  obtain ⟨x₁,p₁⟩ := hs.forward par H base ((abs_lt.mp hk).2.le)
    (fun j hj => (abs_le.mp (pre j hj).1).1)
  obtain ⟨x₂,p₂⟩ := hs.reflect.forward par H (by simp [base])
    (by simp only [Pi.neg_apply]; linarith [(abs_lt.mp hk).1])
    (fun j hj => by simp only [Pi.neg_apply]; linarith [(abs_le.mp (pre j hj).1).2])
  simp only [Pi.neg_apply] at x₂ p₂
  apply rz.not_lt
  simp only [R,max_lt_iff,sub_neg,abs_lt]
  exact ⟨⟨by linarith,x₁⟩,⟨by linarith,p₁⟩⟩

structure Run (a b c B : ℝ) (x p w y f g : ℝ → ℝ) : Prop where
  par : Calibration a b c B
  base : x 0 = 0
  hw : w 0 = 0
  hy : y 0 = 0
  law : ∀ t ≥ 0, System a b c x p w y f g 0 t
  bounds : ∀ t ≥ 0, |x t| < 2.2 ∧ |p t| < 3

theorem global_bounded_kick (par : Calibration a b c B) (H : Outer B P r)
    (hf : Load f) (hg : Load g) {v : ℝ} (hk : 2*Real.pi*|v| ≤ 12.05) :
    ∃ x p w y : ℝ → ℝ, p 0 = v ∧ Run a b c B x p w y f g := by
  obtain ⟨x,p,w,y,hx,hp,hw,hy,h⟩ := global_kick par.box hf hg v
  exact ⟨x,p,w,y,hp,par,hx,hw,hy,h,
    fun t ht => (h t ht).enclosed par H hx hw hy (hp.symm ▸ hk)⟩

theorem Run.aux (h : Run a b c B x p w y f g) (ht : 0 ≤ t) :
    auxE (w t) (y t) ≤ 0.0784 :=
  (h.law t ht).energy (by norm_num [auxE,h.hw,h.hy]) fun i hi => (h.bounds i hi.1).2.le

theorem Run.scalar (h : Run a b c B x p w y f g) (hs : 0 ≤ s) (st : s ≤ t) :
    Scalar a b c x p (fun z => 0.015*y z+f z) s t :=
  ((h.law t (hs.trans st)).restrict hs st le_rfl).reduce (h.aux hs)
    fun i hi => (h.bounds i (hs.trans hi.1)).2.le

end Rotor.Trap
end
