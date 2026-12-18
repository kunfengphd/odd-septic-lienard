import EndExtraShield

/-! Joint continuity at a lost crossing follows from compactness of the
part of the shot on which both terminal ordinates have positive size. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit DGlobal

variable {μ : Model} {l : Tail} {p : Data} {t b σ : ℝ}

theorem small_force (l : Tail) (p : Data) (hb : 0 < b) :
    ∃ d > 0, ∀ᶠ q : Data in 𝓝 p, ∀ z ∈ Ioo (0:ℝ) d, |friction l q.1 z| < b := by
  let F := fun a : Data × ℝ => |friction l a.1.1 a.2|
  have hf : Continuous F := by
    have hi := (smooth_high l 1).continuous
    unfold F friction
    fun_prop
  have h0 : F (p,0) < b := by simpa [F,friction,high_zero] using hb
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (eventually_lt_nhds h0))
  refine ⟨d,hd,Metric.eventually_nhds_iff.mpr ⟨d,hd,?_⟩⟩
  intro q hq z hz
  refine hh (y := (q,z)) ?_
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hz.1]
  exact ⟨hq,hz.2⟩

/-- The minimum of the two trace magnitudes tends to zero at every
peak outside the two-hit domain. -/
theorem small_min (ht : 0 < t) (hn : ¬ live μ t) (hb : 0 < b) :
    ∀ᶠ q in 𝓝 ((knobs μ,t) : Data),
      |trace μ.tail (-1) q| < b ∨ |trace μ.tail 1 q| < b := by
  let p := (knobs μ,t)
  have hp : 0 < p.2 := ht
  have he : 0 < p.1.1 := μ.positive
  have hb' : 0 < b/4 := by positivity
  obtain ⟨d,hd,hf⟩ := small_force μ.tail p hb'
  by_contra! h
  apply hn
  apply live_of_separated ht (lt_min hd hb')
  intro hu
  have hv : Tendsto (peak μ.tail) (𝓝 p) (𝓝 (z0 μ t)) :=
    (peak_smooth μ.tail hp).continuousAt
  have h₁ : ∀ᶠ q in 𝓝 p, 0 < q.1.1 := continuousAt_fst.fst.eventually (eventually_gt_nhds he)
  have h₂ : ∀ᶠ q in 𝓝 p, 0 < q.2 := continuousAt_snd.eventually (eventually_gt_nhds hp)
  obtain ⟨q,⟨ha,hb₁⟩,he',ht',hf',hn'⟩ :=
    (h.and_eventually (h₁.and (h₂.and (hf.and (hv.eventually hu))))).exists
  let ν : Model := ⟨μ.tail,q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2,he',μ.shape⟩
  have hl : live ν q.2 := by
    apply (both (p := q) ht').mpr
    exact ⟨trace_ne.mp (abs_pos.mp (hb.trans_le ha)),trace_ne.mp (abs_pos.mp (hb.trans_le hb₁))⟩
  apply hn'
  apply separated_both hl hb' hf'
  · rwa [show 4*(b/4) = b by ring]
  rwa [show 4*(b/4) = b by ring]

theorem traces_continuous (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    ContinuousAt (trace μ.tail (-1)) (knobs μ,t) ∧
      ContinuousAt (trace μ.tail 1) (knobs μ,t) := by
  let p : Data := (knobs μ,t)
  have hp : 0 < p.2 := ht
  by_cases hd : live μ t
  · obtain ⟨h,k⟩ := (both hp).mp hd
    exact ⟨(h.analytic hp).continuousAt,(k.analytic hp).continuousAt⟩
  have hm := one_hit (μ := μ) hl ht
  rcases le_total 0 μ.c with hc|hc
  · have hc' := (hm.1 hc).analytic hp
    refine ⟨hc'.continuousAt,Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    have h0 : trace μ.tail 1 p = 0 := by
      by_contra hn
      exact hd ((both hp).mpr ⟨hm.1 hc,trace_ne.mp hn⟩)
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hε (abs_pos.mpr (hm.1 hc).nonzero))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
    filter_upwards [small_min ht hd hb,
      hc'.continuousAt.abs.eventually (eventually_gt_nhds h₂)] with q hq hq'
    rw [Real.dist_eq,h0,sub_zero]
    exact (hq.resolve_left hq'.not_gt).trans h₁
  have hc' := (hm.2 hc).analytic hp
  refine ⟨Metric.tendsto_nhds.mpr ?_,hc'.continuousAt⟩
  intro ε hε
  have h0 : trace μ.tail (-1) p = 0 := by
    by_contra hn
    exact hd ((both hp).mpr ⟨trace_ne.mp hn,hm.2 hc⟩)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hε (abs_pos.mpr (hm.2 hc).nonzero))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
  filter_upwards [small_min ht hd hb,
    hc'.continuousAt.abs.eventually (eventually_gt_nhds h₂)] with q hq hq'
  rw [Real.dist_eq,h0,sub_zero]
  exact (hq.resolve_right hq'.not_gt).trans h₁

theorem shooting_continuity (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    ContinuousAt (extended μ.tail) (knobs μ,t) ∧
    (live μ t → AnalyticAt ℝ (extended μ.tail) (knobs μ,t) ∧
      extended μ.tail (knobs μ,t) = E μ t) ∧
    (extended μ.tail (knobs μ,t) = 0 ↔ live μ t ∧ E μ t = 0) := by
  obtain ⟨ha,hb⟩ := traces_continuous (μ := μ) hl ht
  refine ⟨((ha.pow 2).sub (hb.pow 2)).div_const 2,fun h => ⟨analytic h,agrees h⟩,?_,?_⟩
  · intro hz
    have h := regular_zero hl ht hz
    exact ⟨h,(agrees h).symm.trans hz⟩
  exact fun h => (agrees h.1).trans h.2

end Rotor.EndTrace
end
