import CaptureCompare

/-! Reflection and two-sided speed comparison with the physical coefficient boxes. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {s t l r a b c B : ℝ} {x p u w y f g P : ℝ → ℝ}

structure Calibration (a b c B : ℝ) : Prop where
  ha : |a+6.890625| ≤ 0.01
  hb : |b-B| ≤ 0.01
  hc : |c-0.05| ≤ 0.01
  nom : B = 10.954931640625 ∨ B = 12

theorem Calibration.box (h : Calibration a b c B) : Box a b c := by
  apply papers_boxes h.ha _ h.hc
  rcases h.nom with rfl | rfl
  · exact Or.inl h.hb
  · exact Or.inr h.hb

def corner (B δ : ℝ) := damp (-6.890625+δ) (B+δ) (0.05+δ)

theorem Calibration.order (h : Calibration a b c B) (q : ℝ) :
    corner B (-0.01) q ≤ damp a b c q ∧ damp a b c q ≤ corner B 0.01 q := by
  have h₁ := abs_le.mp h.ha
  have h₂ := abs_le.mp h.hb
  have h₃ := abs_le.mp h.hc
  have h₄ : 0 ≤ q^4 := by positivity
  unfold corner damp
  constructor
  · linarith only [h₃.1, mul_le_mul_of_nonneg_right h₁.1 h₄,
      mul_le_mul_of_nonneg_right h₂.1 (sq_nonneg q)]
  · linarith only [h₃.2, mul_le_mul_of_nonneg_right h₁.2 h₄,
      mul_le_mul_of_nonneg_right h₂.2 (sq_nonneg q)]

structure Scalar (a b c : ℝ) (x p u : ℝ → ℝ) (s t : ℝ) : Prop where
  ord : s ≤ t
  acX : AbsolutelyContinuousOnInterval x s t
  acP : AbsolutelyContinuousOnInterval p s t
  dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (p z) z ∧
    HasDerivAt p (-x z-damp a b c (x z)*p z+u z) z ∧ |u z| ≤ 0.007

theorem System.reduce (h : System a b c x p w y f g s t) (aux : auxE (w s) (y s) ≤ 0.0784)
    (bound : ∀ z ∈ Icc s t, |p z| ≤ 3) :
    Scalar a b c x p (fun z => 0.015*y z+f z) s t :=
  ⟨h.ord,h.acX,h.acV,h.scalar aux bound⟩

theorem Scalar.reflect (h : Scalar a b c x p u s t) : Scalar a b c (-x) (-p) (-u) s t := by
  refine ⟨h.ord,h.acX.neg,h.acP.neg,?_⟩
  filter_upwards [h.dyn] with z hz hj
  obtain ⟨hx,hp,hu⟩ := hz hj
  refine ⟨hx.neg,?_,by simpa only [Pi.neg_apply,abs_neg] using hu⟩
  convert hp.neg using 1 <;> first | rfl | (simp only [Pi.neg_apply,damp]; ring)

theorem Scalar.restrict (h : Scalar a b c x p u s t) (sl : s ≤ l) (lr : l ≤ r)
    (rt : r ≤ t) : Scalar a b c x p u l r := by
  have hsub : [[l,r]] ⊆ [[s,t]] := by
    rw [uIcc_of_le h.ord,uIcc_of_le lr]
    exact Icc_subset_Icc sl rt
  refine ⟨lr,h.acX.mono hsub,h.acP.mono hsub,?_⟩
  filter_upwards [h.dyn] with z hz hj
  exact hz (Icc_subset_Icc sl rt hj)

theorem Scalar.xcont (h : Scalar a b c x p u s t) : ContinuousOn x (Icc s t) := by
  rw [← uIcc_of_le h.ord]
  exact h.acX.continuousOn

theorem Scalar.pcont (h : Scalar a b c x p u s t) : ContinuousOn p (Icc s t) := by
  rw [← uIcc_of_le h.ord]
  exact h.acP.continuousOn

theorem Scalar.advance (h : Scalar a b c x p u s t)
    (orient : ∀ z ∈ Icc s t, 0 ≤ p z) : x s ≤ x t := by
  apply sub_nonneg.mp
  rw [← h.acX.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict h.ord
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h.dyn] with z hz hj
  rw [(hz hj).1.deriv]
  exact orient z hj

theorem Scalar.region (h : Scalar a b c x p u s t) (orient : ∀ z ∈ Icc s t, 0 ≤ p z)
    (hl : l ≤ x s) (hr : x t ≤ r) : MapsTo x (Icc s t) (Icc l r) := by
  intro z hz
  exact ⟨hl.trans ((h.restrict le_rfl hz.1 hz.2).advance
      (fun i hi => orient _ (Icc_subset_Icc le_rfl hz.2 hi))),
    ((h.restrict hz.1 hz.2 le_rfl).advance
      (fun i hi => orient _ (Icc_subset_Icc hz.1 le_rfl hi))).trans hr⟩

theorem Scalar.upper (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Profile (corner B (-0.01)) P 0.007 l r) (orient : ∀ z ∈ Icc s t, 0 ≤ p z)
    (hl : l ≤ x s) (hr : x t ≤ r) (start : p s ≤ P (x s)) : p t ≤ P (x t) := by
  have map := h.region orient hl hr
  have hd := H.compare (u := u) (σ := 1) par.box h.ord h.acX h.acP map orient
  have hm : 1*((p t)^2-(P (x t))^2) ≤ 0 := by
    apply hd
    · filter_upwards [h.dyn] with z hz hj
      obtain ⟨hx,hp,hu⟩ := hz hj
      exact ⟨hx,hp,by linarith only [(par.order (x z)).1],by linarith only [(abs_le.mp hu).2]⟩
    · linarith only [pow_le_pow_left₀ (orient s (left_mem_Icc.mpr h.ord)) start 2]
  nlinarith only [hm,H.nonneg _ (map (right_mem_Icc.mpr h.ord)),orient t (right_mem_Icc.mpr h.ord)]

theorem Scalar.lower (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Profile (corner B 0.01) P (-0.007) l r) (orient : ∀ z ∈ Icc s t, 0 ≤ p z)
    (hl : l ≤ x s) (hr : x t ≤ r) (start : P (x s) ≤ p s) : P (x t) ≤ p t := by
  have map := h.region orient hl hr
  have hd := H.compare (u := u) (σ := -1) par.box h.ord h.acX h.acP map orient
  have hm : -1*((p t)^2-(P (x t))^2) ≤ 0 := by
    apply hd
    · filter_upwards [h.dyn] with z hz hj
      obtain ⟨hx,hp,hu⟩ := hz hj
      exact ⟨hx,hp,by linarith only [(par.order (x z)).2],by linarith only [(abs_le.mp hu).1]⟩
    · linarith only [pow_le_pow_left₀ (H.nonneg _ (map (left_mem_Icc.mpr h.ord))) start 2]
  nlinarith only [hm,H.nonneg _ (map (right_mem_Icc.mpr h.ord)),orient t (right_mem_Icc.mpr h.ord)]

end Rotor.Trap
end
