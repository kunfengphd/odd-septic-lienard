import OddAxis
import OddAxisBarrier
import OddPhase

/-! The two-hit domain is an open upward subset of the height line. Both
the existence of the hits and their transversality follow from the ODE. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t v s : ℝ} {x y : ℝ → ℝ}

def law (μ : Model) : OddBarrier.Law :=
  ⟨force μ,(force_smooth μ).of_le (by norm_num),force_zero μ⟩

/-- In either time direction a first contact with the axis is transverse,
since the stationary point cannot lie on a nonconstant finite trajectory. -/
theorem first_contact (ht : 0 < t) (hx : x 0 = Real.sqrt (2*t))
    (hy : y 0 = law μ (Real.sqrt (2*t)))
    (hd : ∀ p ∈ uIcc 0 s, OddBarrier.SolvesAt (law μ) x y p)
    (he : x s = 0) (hp : ∀ u ∈ Ico (0:ℝ) 1, 0 < x (u*s)) :
    PhysicalHit μ.tail (z0 μ t) s (y s) := by
  let f := fun p => (knobs μ,x p,y p)
  have h : Segment μ.tail s (z0 μ t) f := by
    refine ⟨Prod.ext rfl (Prod.ext hx hy),?_⟩
    intro j hj
    exact (hasDerivAt_const j (knobs μ)).prodMk (hd j hj).vector
  refine ⟨fun j => (x j,y j),Prod.ext hx hy,fun j hj => (hd j hj).vector,he,rfl,?_,hp⟩
  have hn : field μ.tail (z0 μ t) ≠ 0 := by
    intro eq
    have hy' := congrArg (fun q : Point => q.2.2) eq
    exact (neg_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos ht)).ne') hy'
  have hne := OddAxis.field_nonzero (s := s) (z := z0 μ t) ⟨f,h⟩ hn
  rw [h.eval] at hne
  intro hz
  apply hne
  simp [field,f,he,hz,friction,high_zero]

theorem live_of_shots (ht : 0 < t)
    (h₁ : OddBarrier.Arrives (law μ) (Real.sqrt (2*t)))
    (h₂ : OddBarrier.Arrives (-(law μ)) (Real.sqrt (2*t))) : live μ t := by
  obtain ⟨X,Y,r,hr,hX,hY,hR,hf,hp⟩ := h₁
  obtain ⟨x,y,l,hl,hx,hy,hL,hs,hq⟩ := h₂
  let U := fun p => x (-p)
  let V := fun p => -y (-p)
  have hu : U 0 = Real.sqrt (2*t) := by simp [U,hx]
  have hv : V 0 = law μ (Real.sqrt (2*t)) := by simp [V,hy]
  refine ⟨V (-l) + Y r,ht,-l,r,V (-l),Y r,neg_neg_of_pos hl,hr,?_,?_,rfl⟩
  · apply first_contact ht hu hv _ (by simp [U,hL])
    · intro p h
      unfold U
      rw [mul_neg,neg_neg]
      exact hq _ ⟨mul_nonneg h.1 hl.le,by simpa using mul_lt_mul_of_pos_right h.2 hl⟩
    · rw [uIcc_of_ge (neg_nonpos.mpr hl.le)]
      intro p h
      have hs' := OddBarrier.reverse_at (s := p) (hs _ ⟨by linarith [h.2],by linarith [h.1]⟩)
      have d := hs'.dx
      rw [OddBarrier.reverse_apply,OddBarrier.reverse_apply,neg_neg] at d
      exact ⟨d,hs'.dy⟩
  · apply first_contact ht hX hY _ hR
    · intro p h
      exact hp _ ⟨mul_nonneg h.1 hr.le,by simpa using mul_lt_mul_of_pos_right h.2 hr⟩
    · rwa [uIcc_of_le hr.le]

theorem live.higher (h : live μ t) (hv : t < v) : live μ v := by
  have e := h.excursion
  have e' : OddBarrier.Excursion (law μ) t (fun j => Xp μ j t) (fun j => Yp μ j t)
      (L μ t) (R μ t) :=
    ⟨e.left,e.right,fun j hj => ⟨(e.ode j hj).dx,(e.ode j hj).dy⟩,e.peak,e.turn,
      e.start,e.finish,e.positive⟩
  obtain ⟨hl,hr,_⟩ := endpoints h
  obtain ⟨hf,hb⟩ := e'.higher_both hl hr hv
  exact live_of_shots (h.hits.1.trans hv) hf hb

theorem live_open (μ : Model) : IsOpen {t | live μ t} :=
  isOpen_iff_mem_nhds.mpr fun _ h => live.near h

theorem live_interval (μ : Model) : ({t | live μ t} : Set ℝ).OrdConnected := by
  constructor
  intro x hx y _ v hv
  rcases hv.1.eq_or_lt with rfl | h
  · exact hx
  · exact live.higher hx h

theorem live_axis {d : ℝ}
    (hl : ∀ t, live μ t → t ≤ d →
      0 < Septic.Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t) :
    T35.SchwarzGlobal.Axis {t | live μ t} (OddAxis.X μ.tail (knobs μ))
      (OddAxis.Y μ.tail (knobs μ)) (OddAxis.D μ.tail (knobs μ)) d :=
  OddAxis.axis (live_interval μ) (live_open μ) (fun _ h => h) hl

end Rotor.OddOrbit
end
