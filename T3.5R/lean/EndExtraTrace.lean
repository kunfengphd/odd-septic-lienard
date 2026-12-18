import PeakExtraGlobal

/-! A single first hit is defined independently in each time direction.
The convention of assigning zero to the missing hit is confined to these
traces; the original physical return map keeps its natural open domain. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit

def Hit (l : Tail) (σ : ℝ) (p : Data) :=
  ∃ s u : ℝ, 0 < σ*s ∧ PhysicalHit l (peak l p) s u

open Classical in
def trace (l : Tail) (σ : ℝ) (p : Data) :=
  if Hit l σ p then endpoint l σ p else 0

def extended (l : Tail) (p : Data) := ((trace l (-1) p)^2 - (trace l 1 p)^2)/2

variable {μ : Model} {l : Tail} {p : Data} {t σ : ℝ}

theorem Hit.open_at (h : Hit l σ p) (ht : 0 < p.2) : ∀ᶠ q in 𝓝 p, Hit l σ q := by
  obtain ⟨s,u,hs,hh⟩ := h
  obtain ⟨T,hT,hc,_,hf⟩ := first_ordinate ht (physical_iff.mp hh).1
  have htp : 0 < σ * T p := by rw [hT]; exact hs
  filter_upwards [hf,(show ContinuousAt (fun w => σ * T w) p from
    continuousAt_const.mul hc.continuousAt).eventually (eventually_gt_nhds htp)] with q hq hv
  exact ⟨T q,_,hv,physical_iff.mpr ⟨hq,rfl⟩⟩

theorem Hit.analytic (h : Hit l σ p) (ht : 0 < p.2) : AnalyticAt ℝ (trace l σ) p := by
  have he : endpoint l σ =ᶠ[𝓝 p] trace l σ :=
    (h.open_at ht).mono fun _ hw => (ite_eq_left hw).symm
  obtain ⟨s,u,hs,hh⟩ := h
  exact (endpoint_regular ht hh hs).2.congr he

theorem Hit.nonzero (h : Hit l σ p) : trace l σ p ≠ 0 := by
  rw [trace,ite_eq_left h]
  obtain ⟨s,u,hs,hh⟩ := h
  rw [endpoint_eq hh hs]
  exact right_ne_zero_of_mul (hh.orientation (right_ne_zero_of_mul hs.ne')).ne

theorem trace_ne : trace l σ p ≠ 0 ↔ Hit l σ p := by
  constructor
  · intro hn
    by_contra hh
    exact hn (ite_eq_right hh)
  exact Hit.nonzero

theorem both (ht : 0 < p.2) :
    p ∈ domain l ↔ Hit l (-1) p ∧ Hit l 1 p := by
  constructor
  · rintro ⟨_,_,s,r,u,v,hs,hr,h,k,_⟩
    exact ⟨⟨s,u,by simpa using hs,h⟩,⟨r,v,by simpa using hr,k⟩⟩
  rintro ⟨⟨s,u,hs,h⟩,⟨r,v,hr,k⟩⟩
  exact ⟨u+v,ht,s,r,u,v,by simpa using hs,by simpa using hr,h,k,rfl⟩

theorem agrees (h : p ∈ domain l) : extended l p = energy l p := by
  have ht : 0 < p.2 := by obtain ⟨_,ht,_⟩ := h; exact ht
  obtain ⟨hl,hr⟩ := (both ht).mp h
  rw [extended,trace,trace,ite_eq_left hl,ite_eq_left hr]
  rfl

theorem analytic (hp : p ∈ domain l) : AnalyticAt ℝ (extended l) p :=
  (energy_analytic _ _ hp).congr (((domain_open _).eventually_mem hp).mono
    fun _ h => (agrees h).symm)

theorem arrival_nonpositive {G : OddBarrier.Law} {A d : ℝ} (hd : 0 < d)
    (hA : d < A) (hf : G d < 0) : OddBarrier.Arrives G A := by
  apply DGlobal.arrive (hd.trans hA) (lt_min hd (neg_pos.mpr hf))
  intro x y s h hx
  have hs := right_mem_Icc.mpr h.time
  have hx' := (h.pos _ hs).le
  rcases le_total d (x s) with he|he
  · exact ((min_le_left _ _).trans he).trans (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨j,hj,hj'⟩ := intermediate_value_Icc' h.time
    (show ContinuousOn x (Icc 0 s) from fun i hi => (h.sol i hi).dx.continuousAt.continuousWithinAt)
    (show d ∈ Icc (x s) (x 0) from ⟨he,hA.le.trans_eq hx.symm⟩)
  have hy : y j ≤ G d := by simpa only [hj'] using sub_nonpos.mp (h.velocity hj)
  have he' := h.falling hj hs hj.2
  exact (((min_le_right _ _).trans (neg_le_neg (he'.trans hy))).trans
    (neg_le_abs _)).trans (le_add_of_nonneg_left hx')

theorem positive_hit (ht : 0 < t) (h : OddBarrier.Arrives (law μ) (Real.sqrt (2*t))) :
    Hit μ.tail 1 (knobs μ,t) := by
  obtain ⟨X,Y,r,hr,hX,hY,hR,hf,hp⟩ := h
  refine ⟨r,Y r,by simpa using hr,first_contact ht hX hY ?_ hR ?_⟩
  · rwa [uIcc_of_le hr.le]
  intro p hu
  exact hp _ ⟨mul_nonneg hu.1 hr.le,by simpa using mul_lt_mul_of_pos_right hu.2 hr⟩

theorem negative_hit (ht : 0 < t) (h : OddBarrier.Arrives (-(law μ)) (Real.sqrt (2*t))) :
    Hit μ.tail (-1) (knobs μ,t) := by
  obtain ⟨x,y,s,hs,hx,hy,hL,hf,hp⟩ := h
  let U := fun p => x (-p)
  let V := fun p => -y (-p)
  have hu : U 0 = Real.sqrt (2*t) := by simp [U,hx]
  have hv : V 0 = law μ (Real.sqrt (2*t)) := by simp [V,hy]
  refine ⟨-s,V (-s),by simpa using hs,first_contact ht hu hv ?_ (by simp [U,hL]) ?_⟩
  · rw [uIcc_of_ge (neg_nonpos.mpr hs.le)]
    intro p hh
    have hw := OddBarrier.reverse_at (s := p) (hf _ ⟨by linarith [hh.2],by linarith [hh.1]⟩)
    have d := hw.dx
    rw [OddBarrier.reverse_apply,OddBarrier.reverse_apply,neg_neg] at d
    exact ⟨d,hw.dy⟩
  intro p hh
  unfold U
  rw [mul_neg,neg_neg]
  exact hp _ ⟨mul_nonneg hh.1 hs.le,by simpa using mul_lt_mul_of_pos_right hh.2 hs⟩

theorem one_hit (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    (0 ≤ μ.c → Hit μ.tail (-1) (knobs μ,t)) ∧
    (μ.c ≤ 0 → Hit μ.tail 1 (knobs μ,t)) := by
  by_cases hc : μ.c = 0
  · obtain ⟨ha,hb⟩ := (both (p := (knobs μ,t)) ht).mp
      (live_focus (μ := μ) hl (by simp [hc]) ht)
    exact ⟨fun _ => ha,fun _ => hb⟩
  let g := fun x : ℝ => OddRoots.R μ.tail (x^2) + μ.a*x^4 + μ.b*x^2 + μ.c
  have h : Continuous g := by
    have hR := R_continuous μ.tail
    unfold g
    fun_prop
  have h₀ : g 0 = μ.c := by simp [g,R_zero hl]
  have hs := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  have hi : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (Real.sqrt (2*t)) := Ioo_mem_nhdsGT hs
  constructor
  · intro hpos
    have hf : 0 < g 0 := (hpos.lt_of_ne (Ne.symm hc)).trans_eq h₀.symm
    obtain ⟨d,hd,hg⟩ := (hi.and ((h.continuousAt.eventually (eventually_gt_nhds hf)).filter_mono
      nhdsWithin_le_nhds)).exists
    apply negative_hit ht (arrival_nonpositive hd.1 hd.2 ?_)
    change -force μ d < 0
    rw [force_factored]
    exact neg_neg_of_pos (mul_pos μ.positive (mul_pos hd.1 hg))
  intro hneg
  have hf : g 0 < 0 := h₀.trans_lt (hneg.lt_of_ne hc)
  obtain ⟨d,hd,hg⟩ := (hi.and ((h.continuousAt.eventually (eventually_lt_nhds hf)).filter_mono
    nhdsWithin_le_nhds)).exists
  apply positive_hit ht (arrival_nonpositive hd.1 hd.2 ?_)
  change force μ d < 0
  rw [force_factored]
  exact mul_neg_of_pos_of_neg μ.positive (mul_neg_of_pos_of_neg hd.1 hg)

theorem regular_zero (hl : OddRoots.High μ.tail) (ht : 0 < t)
    (hz : extended μ.tail (knobs μ,t) = 0) : live μ t := by
  apply (both (p := (knobs μ,t)) ht).mpr
  have h := one_hit (μ := μ) hl ht
  unfold extended at hz
  rcases le_total 0 μ.c with hc|hc
  · refine ⟨h.1 hc,trace_ne.mp ?_⟩
    intro he
    rw [he] at hz
    nlinarith [sq_pos_of_ne_zero (h.1 hc).nonzero]
  refine ⟨trace_ne.mp ?_,h.2 hc⟩
  intro he
  rw [he] at hz
  nlinarith [sq_pos_of_ne_zero (h.2 hc).nonzero]

end Rotor.EndTrace
end
