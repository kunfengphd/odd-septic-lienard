import DShield

/-! An arc cannot be lost in a limit of nonpositive energy
displacements while the force has a uniform positive initial portion. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {t j d b : ℝ} {l : Tail} {z : Point} {f : ℝ → Point}

def separated (l : Tail) (b : ℝ) (z : Point) : Prop :=
  ∀ s : ℝ, (∀ p ∈ uIcc 0 s, 0 < (state l (p,z)).2.1) →
    b ≤ (state l (s,z)).2.1 + |(state l (s,z)).2.2|

theorem shield_state (hp : live μ t) (he : E μ t ≤ 0) (hb : 0 < b)
    (hbd : b ≤ d) (hd : d < Real.sqrt (2*t)) (hf : b ≤ force μ d)
    (hn : ∀ u ∈ Ioo 0 d, 0 ≤ force μ u) : separated μ.tail b (z0 μ t) := by
  intro s hs
  have e := hp.excursion
  have hm : s ∈ Icc (L μ t) (R μ t) := by
    constructor
    · by_contra! h
      exact (hs (L μ t) (by rw [uIcc_of_ge (h.trans e.left).le]; exact ⟨h.le,e.left.le⟩)).ne'
        e.start
    · by_contra! h
      exact (hs (R μ t) (by rw [uIcc_of_le (e.right.trans h).le]; exact ⟨e.right.le,h.le⟩)).ne'
        e.finish
  have he' : Yp μ (L μ t) t ^ 2 ≤ Yp μ (R μ t) t ^ 2 := by
    change (Yp μ (L μ t) t ^ 2 - Yp μ (R μ t) t ^ 2) / 2 ≤ 0 at he
    linarith
  exact shield e he' hb hbd (by simpa only [Xp,state_zero,z0,peak] using hd) hf hn hm

theorem shield_limit (hf : Segment l j z f)
    (hx : ∀ p ∈ uIcc 0 j, 0 < (f p).2.1)
    (h : ∃ᶠ w in 𝓝 z, separated l b w) : b ≤ (f j).2.1 + |(f j).2.2| := by
  have hn : ∀ᶠ w in 𝓝 z, ∀ p ∈ uIcc 0 j, 0 < (state l (p,w)).2.1 := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro p hp
    have h0 : 0 < (state l (p,z)).2.1 := by rw [(hf.restrict hp).eval]; exact hx _ hp
    have he := (hf.restrict hp).smooth.1.snd.fst.continuousAt.eventually (eventually_gt_nhds h0)
    exact (show ContinuousAt (fun a : Point × ℝ => (a.2,a.1)) (z,p) from
      continuousAt_snd.prodMk continuousAt_fst).eventually he
  have hc := hf.smooth.1.snd.continuousAt.comp (f := fun w => (j,w))
    (x := z) (continuousAt_const.prodMk continuousAt_id)
  by_contra! hu
  rw [← hf.eval] at hu
  have hl := (hc.fst.add hc.snd.abs).eventually (gt_mem_nhds hu)
  obtain ⟨w,hw,hw',hw''⟩ := (h.and_eventually (hn.and hl)).exists
  exact (hw j hw').not_gt hw''

theorem live_of_separated (ht : 0 < t) (hb : 0 < b)
    (h : ∃ᶠ w in 𝓝 (z0 μ t), separated μ.tail b w) : live μ t := by
  have hu := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  apply live_of_shots ht
  · apply arrive hu hb
    intro x y s g h₀
    have hf : Segment μ.tail s (z0 μ t) (fun j => (knobs μ,x j,y j)) := by
      refine ⟨Prod.ext rfl (Prod.ext h₀ (g.turn.trans (congrArg (law μ).f h₀))),?_⟩
      rw [uIcc_of_le g.time]
      exact fun j hj => (hasDerivAt_const j (knobs μ)).prodMk (g.sol j hj).vector
    exact shield_limit hf (by rw [uIcc_of_le g.time]; exact g.pos) h
  · apply arrive hu hb
    intro x y s g h₀
    have hf : Segment μ.tail (-s) (z0 μ t) (fun j => (knobs μ,x (-j),-y (-j))) := by
      have hy : -y 0 = law μ (Real.sqrt (2*t)) := by simp [g.turn,h₀]
      refine ⟨?_,?_⟩
      · simp only [neg_zero]
        exact Prod.ext rfl (Prod.ext h₀ hy)
      rw [uIcc_of_ge (neg_nonpos.mpr g.time)]
      intro j hj
      have w := OddBarrier.reverse_at (s := j) (g.sol (-j) ⟨by linarith [hj.2],by linarith [hj.1]⟩)
      have d := w.dx
      rw [OddBarrier.reverse_apply,OddBarrier.reverse_apply,neg_neg] at d
      exact (hasDerivAt_const j (knobs μ)).prodMk (d.prodMk w.dy)
    have H := shield_limit hf (by
      rw [uIcc_of_ge (neg_nonpos.mpr g.time)]
      exact fun p hp => g.pos _ ⟨by linarith [hp.2],by linarith [hp.1]⟩) h
    simpa only [neg_neg,abs_neg] using H

theorem frequent_live {ι : Type*} {F : Filter ι} {m : ι → Model} {v : ι → ℝ}
    (ht : 0 < t) (hm : Tendsto (fun i => z0 (m i) (v i)) F (𝓝 (z0 μ t)))
    (hl : ∀ i, (m i).tail = μ.tail) (hb : 0 < b) (hbd : b ≤ d)
    (h : ∃ᶠ i in F, live (m i) (v i) ∧ E (m i) (v i) ≤ 0 ∧
      d < Real.sqrt (2*v i) ∧ b ≤ force (m i) d ∧
      ∀ u ∈ Ioo 0 d, 0 ≤ force (m i) u) : live μ t := by
  apply live_of_separated ht hb
  intro hn
  obtain ⟨i,⟨hp,he,hd,hf,hg⟩,hi⟩ := (h.and_eventually (hm.eventually hn)).exists
  apply hi
  have hw := shield_state hp he hb hbd hd hf hg
  rw [hl i] at hw
  exact hw

end Rotor.DGlobal
end
