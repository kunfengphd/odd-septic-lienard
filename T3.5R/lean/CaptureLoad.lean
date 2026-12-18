import CaptureEnergy
import CaptureExtend

/-! Measurable loads may be shifted into the state by their primitives. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

structure Load (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∀ᵐ t, |f t| ≤ 0.0025

variable {f g : ℝ → ℝ} {t : ℝ}

def primitive (f : ℝ → ℝ) (s : ℝ) := ∫ z in (0:ℝ)..s, f z

theorem Load.local_int (h : Load f) : LocallyIntegrable f volume := by
  intro x
  refine ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩
  have hc : IntegrableOn (fun _ => (0.0025:ℝ)) (Icc (x-1) (x+1)) volume :=
    integrableOn_const (measure_Icc_lt_top.ne)
  exact Integrable.mono' hc h.measurable.aestronglyMeasurable
    ((ae_restrict_of_ae h.bounded).mono fun t ht => by rwa [Real.norm_eq_abs])

theorem Load.every (h : Load f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((h.local_int.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem Load.ac (h : Load f) (t : ℝ) : AbsolutelyContinuousOnInterval (primitive f) 0 t :=
  (h.every 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem Load.deriv (h : Load f) : ∀ᵐ t, HasDerivAt (primitive f) (f t) t :=
  (LocallyIntegrable.ae_hasDerivAt_integral h.local_int).mono (fun _ h => h 0)

theorem Load.cont (h : Load f) : Continuous (primitive f) :=
  intervalIntegral.continuous_primitive h.every 0

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)
def shift (f g : ℝ → ℝ) (s : ℝ) : State := ((0,primitive f s),(0,primitive g s))

theorem shift_cont (hf : Load f) (hg : Load g) : Continuous (shift f g) :=
  (continuous_const.prodMk hf.cont).prodMk (continuous_const.prodMk hg.cont)

theorem shift_zero (f g : ℝ → ℝ) : shift f g 0 = 0 := by
  simp [shift,primitive]

def rotor (a b c : ℝ) (q : State) : State :=
  ((q.1.2,-q.1.1-damp a b c q.1.1*q.1.2 + 0.015*q.2.2),
    (q.2.2,-0.35*q.2.2-12.25*q.2.1 + -0.015*q.1.2))

theorem rotor_c1 (a b c : ℝ) : ContDiff ℝ 1 (rotor a b c) := by
  unfold rotor damp
  fun_prop

theorem ac_of_cont_deriv (ht : 0 ≤ t) (hc : ContinuousOn g (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s) :
    AbsolutelyContinuousOnInterval f 0 t := by
  rcases ht.eq_or_lt with rfl|ht
  · exact (show AbsolutelyContinuousOnInterval (fun _ => f 0) 0 0 from
      (contDiff_const.contDiffOn).absolutelyContinuousOnInterval).congr
      (by intro x hx; simp only [uIcc_self,mem_singleton_iff] at hx; rw [hx])
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le ht.le,contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc ht)]
  exact ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt,
    hc.congr (fun s hs => (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht s hs))⟩

theorem deriv_split {u : ℝ → State} {q : State} (h : HasDerivAt u q t) :
    HasDerivAt (fun s => (u s).1.1) q.1.1 t ∧
    HasDerivAt (fun s => (u s).1.2) q.1.2 t ∧
    HasDerivAt (fun s => (u s).2.1) q.2.1 t ∧
    HasDerivAt (fun s => (u s).2.2) q.2.2 t := by
  have h₁ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h₂ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₁,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₁,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h₂⟩

end Rotor.Trap
end
