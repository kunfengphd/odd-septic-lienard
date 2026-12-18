import MBranchExpansion

/-! At every positive fold the two peak heights are strictly ordered across
the whole parameter interval. The compact sets used below contain only
live, nonpositive gaps, including at a limit point of such gaps. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate MBranch

variable {m : ℝ → Model} {C c d t s l r : ℝ}

structure PeakEnds (m : ℝ → Model) (c l r : ℝ) : Prop where
  lt : l < r
  roots : FullPair (m c) l r
  bounds : ∀ s, low m (c,s) → s ∈ Icc l r

theorem PeakEnds.interior (e : PeakEnds m c l r) (h : neg m (c,s)) : s ∈ Ioo l r := by
  have hs := e.bounds s ⟨h.1,h.2.le⟩
  exact ⟨hs.1.lt_of_ne (by rintro rfl; exact h.2.ne e.roots.2.2.1),
    hs.2.lt_of_ne (by rintro rfl; exact h.2.ne e.roots.2.2.2.1)⟩

theorem Sweep.ends (g : Sweep m) (hf : Fold m C) (hc : c ∈ Ioo 0 C) :
    ∃ l r, PeakEnds m c l r := by
  obtain ⟨t,ht⟩ := (g.neg_iff hf hc.1.le).mpr hc.2
  have hk := g.slice_compact hc.1
  obtain ⟨l,hl,hm⟩ := hk.exists_isLeast ⟨t,ht.1,ht.2.le⟩
  obtain ⟨r,hr,hn⟩ := hk.exists_isGreatest ⟨t,ht.1,ht.2.le⟩
  have ha := (left_test (μ := m c) (t := l) hl.1 hl.2 (fun _ x y => hm ⟨x,y⟩)).1
  have hb := (right_test (μ := m c) (t := r) hr.1 hr.2 (fun _ x y => hn ⟨x,y⟩)).1
  have ht' : low m (c,t) := ⟨ht.1,ht.2.le⟩
  have hlr : l < r := ((hm ht').lt_of_ne (by rintro rfl; exact ht.2.ne ha)).trans_le (hn ht')
  exact ⟨l,r,hlr,fullPair (g.admissible c) (g.regime c hc.1.le)
    (g.pair hc.1 ht) hlr hl.1 hr.1 ha hb,fun _ h => ⟨hm h,hn h⟩⟩

/-- All nonpositive live heights, even a choice not known to be continuous,
converge to the critical peak from below in parameter. -/
theorem Sweep.collapse (g : Sweep m) (hf : Fold m C) (ht : critical (m C) t)
    {u : ℝ → ℝ} (hu : ∀ c ∈ Ioo 0 C, low m (c,u c)) :
    Tendsto u (𝓝[<] C) (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := {q : ℝ × ℝ | ε ≤ dist q.2 t}
  have hs : IsClosed S := isClosed_le continuous_const (continuous_snd.dist continuous_const)
  have hk : IsClosed (Prod.fst '' (band m (C/2) ∩ S)) :=
    (((g.compact (half_pos hf.1)).inter_right hs).image continuous_fst).isClosed
  have hn : C ∉ Prod.fst '' (band m (C/2) ∩ S) := by
    rintro ⟨⟨c,s⟩,⟨⟨_,hh⟩,he⟩,hc⟩
    change c = C at hc
    subst c
    have hz : E (m C) s = 0 := le_antisymm hh.2
      (le_of_not_gt fun h => g.fold_min hf s ⟨hh.1,h⟩)
    have eq : s = t := stationary_unique_peak (g.admissible C) (g.regime C hf.1.le)
      ht.1 ht.2.1 ht.2.2 hh.1 hz
    change ε ≤ dist s t at he
    rw [eq,dist_self] at he
    exact hε.not_ge he
  filter_upwards [nhdsWithin_le_nhds (hk.isOpen_compl.mem_nhds hn),
    Ioo_mem_nhdsLT (half_lt_self hf.1)] with c hc hi
  exact lt_of_not_ge fun h => hc ⟨(c,u c),⟨⟨hi.1.le,hu c
    ⟨(half_pos hf.1).trans hi.1,hi.2⟩⟩,h⟩,rfl⟩

structure PeakBranches (m : ℝ → Model) (C t : ℝ) (u v : ℝ → ℝ) : Prop where
  fold : critical (m C) t
  inner : u C = t
  outer : v C = t
  pair : ∀ c ∈ Ioo 0 C, PeakEnds m c (u c) (v c)
  increasing : StrictMonoOn u (Ioc 0 C)
  decreasing : StrictAntiOn v (Ioc 0 C)
  left : Tendsto u (𝓝[<] C) (𝓝 t)
  right : Tendsto v (𝓝[<] C) (𝓝 t)

theorem Sweep.peak_branches (g : Sweep m) (hf : Fold m C) :
    ∃ t u v, PeakBranches m C t u v := by
  obtain ⟨t,ht⟩ := hf.2
  have ex (c : ℝ) : ∃ l r, (c ∈ Ioo 0 C → PeakEnds m c l r) ∧
      (c = C → l = t ∧ r = t) := by
    by_cases hc : c ∈ Ioo 0 C
    · obtain ⟨l,r,hr⟩ := g.ends hf hc
      exact ⟨l,r,fun _ => hr,fun e => (hc.2.ne e).elim⟩
    exact ⟨t,t,fun h => (hc h).elim,fun _ => ⟨rfl,rfl⟩⟩
  choose u v huv using ex
  have pair (c) (hc : c ∈ Ioo 0 C) := (huv c).1 hc
  have low_both (d) (hd : d ∈ Ioc 0 C) : low m (d,u d) ∧ low m (d,v d) := by
    rcases hd.2.eq_or_lt with he|he
    · subst d
      rw [((huv C).2 rfl).1,((huv C).2 rfl).2]
      exact ⟨⟨ht.1,ht.2.1.le⟩,⟨ht.1,ht.2.1.le⟩⟩
    have h := (pair d ⟨hd.1,he⟩).roots
    exact ⟨⟨h.1,h.2.2.1.le⟩,⟨h.2.1,h.2.2.2.1.le⟩⟩
  have move (c d) (hc : c ∈ Ioc 0 C) (hd : d ∈ Ioc 0 C) (hcd : c < d) :
      u c < u d ∧ v d < v c := by
    have ends := pair c ⟨hc.1,hcd.trans_le hd.2⟩
    have both := low_both d hd
    exact ⟨(ends.interior (g.descend both.1 hc.1.le hcd)).1,
      (ends.interior (g.descend both.2 hc.1.le hcd)).2⟩
  exact ⟨t,u,v,ht,((huv C).2 rfl).1,((huv C).2 rfl).2,pair,
    fun _ hc _ hd hcd => (move _ _ hc hd hcd).1,
    fun _ hc _ hd hcd => (move _ _ hc hd hcd).2,
    g.collapse hf ht (fun c hc => (low_both c ⟨hc.1,hc.2.le⟩).1),
    g.collapse hf ht (fun c hc => (low_both c ⟨hc.1,hc.2.le⟩).2)⟩

theorem peak_branches {μ : Model} (h : coeff μ) (hf : Fold (vary μ) C) :
    ∃ t u v, PeakBranches (vary μ) C t u v := h.cSweep.peak_branches hf

end Rotor.DGlobal
end
