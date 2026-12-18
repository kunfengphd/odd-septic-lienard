import DCompact
import DOrder

/-! A global threshold is attained at a stationary zero.  Compactness is
only imposed on the portion of the nonpositive locus above a positive
parameter. An orbit at any larger parameter would contradict maximality. -/
open Set Filter
open scoped Topology ENat
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

def critical (μ : Model) (t : ℝ) :=
  live μ t ∧ E μ t = 0 ∧ deriv (E μ) t = 0

def pair (μ : Model) : Prop :=
  ∃ l r, l < r ∧ live μ l ∧ live μ r ∧ E μ l = 0 ∧ E μ r = 0 ∧
    deriv (E μ) l < 0 ∧ 0 < deriv (E μ) r

variable {m : ℝ → Model} {μ : Model} {t c a l r : ℝ}

theorem Sweep.slice_compact (g : Sweep m) (hc : 0 < c) :
    IsCompact {s | low m (c,s)} := by
  have hh := ((g.compact hc).inter_right
    (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
      (continuous_const (y := c)))).image continuous_snd
  convert hh using 1
  ext s
  constructor
  · intro h
    exact ⟨(c,s),⟨⟨le_rfl,h⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨p,q⟩,⟨⟨_,hp⟩,he⟩,rfl⟩
    change p = c at he
    exact he ▸ hp

theorem neg_at (h : live μ t) (hn : E μ t < 0) :
    ∀ᶠ x in 𝓝 t, live μ x ∧ E μ x < 0 :=
  h.near.and (h.energy_analytic.continuousAt.eventually (gt_mem_nhds hn))

theorem left_test (hp : live μ t) (hz : E μ t ≤ 0)
    (hm : ∀ x, live μ x → E μ x ≤ 0 → t ≤ x) :
    E μ t = 0 ∧ deriv (E μ) t ≤ 0 := by
  have he : E μ t = 0 := by
    refine hz.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨u,⟨hu,hu'⟩,h₁⟩ := (((neg_at hp h).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin)).exists
    exact h₁.not_ge (hm _ hu hu'.le)
  refine ⟨he,le_of_not_gt fun h => ?_⟩
  obtain ⟨u,hu,hu',h₁⟩ := ((hp.near.filter_mono nhdsWithin_le_nhds).and
    ((signs he h).1.and (show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin))).exists
  exact h₁.not_ge (hm _ hu hu'.le)

theorem right_test (hp : live μ t) (hz : E μ t ≤ 0)
    (hm : ∀ x, live μ x → E μ x ≤ 0 → x ≤ t) :
    E μ t = 0 ∧ 0 ≤ deriv (E μ) t := by
  have he : E μ t = 0 := by
    refine hz.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨u,⟨hu,hu'⟩,h₁⟩ := (((neg_at hp h).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin)).exists
    exact h₁.not_ge (hm _ hu hu'.le)
  refine ⟨he,le_of_not_gt fun h => ?_⟩
  have hd : 0 < deriv (-E μ) t := by rw [deriv.neg]; exact neg_pos.mpr h
  have hv := (signs (f := -E μ) (c := t) (by simp [he]) hd).2
  obtain ⟨u,hu,hu',h₁⟩ := ((hp.near.filter_mono nhdsWithin_le_nhds).and
    (hv.and (show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin))).exists
  exact h₁.not_ge (hm _ hu (neg_pos.mp hu').le)

theorem Sweep.pair (g : Sweep m) (hc : 0 < c) (h : neg m (c,t)) :
    DGlobal.pair (m c) := by
  have hk := g.slice_compact hc
  obtain ⟨l,hl,hm⟩ := hk.exists_isLeast ⟨t,h.1,h.2.le⟩
  obtain ⟨r,hr,hn⟩ := hk.exists_isGreatest ⟨t,h.1,h.2.le⟩
  obtain ⟨ha,hda⟩ := left_test (μ := m c) (t := l) hl.1 hl.2 (fun _ x y => hm ⟨x,y⟩)
  obtain ⟨hb,hdb⟩ := right_test (μ := m c) (t := r) hr.1 hr.2 (fun _ x y => hn ⟨x,y⟩)
  have hlt : l < t := (hm (show low m (c,t) from ⟨h.1,h.2.le⟩)).lt_of_ne
    (by rintro rfl; exact h.2.ne ha)
  have hlr := hlt.trans_le (hn (show low m (c,t) from ⟨h.1,h.2.le⟩))
  have H := g.admissible c
  have Hc := g.regime c hc.le
  exact ⟨l,r,hlr,hl.1,hr.1,ha,hb,hda.lt_of_ne fun e =>
    hlr.ne' (stationary_unique_peak H Hc hl.1 ha e hr.1 hb),
    hdb.lt_of_ne fun e => hlr.ne (stationary_unique_peak H Hc hr.1 hb e.symm hl.1 ha)⟩

theorem Sweep.no_neg_max (g : Sweep m) (hm : ∀ p, 0 < p → ∀ s, low m (p,s) → p ≤ c)
    (hc : 0 < c) (s : ℝ) (hs : live (m c) s) : 0 ≤ E (m c) s := by
  by_contra! he
  have h := (show ContinuousAt (fun x => (x,s)) c from continuousAt_id.prodMk continuousAt_const).eventually
    (g.neg_open.eventually_mem (show (c,s) ∈ {p | neg m p} from ⟨hs,he⟩))
  obtain ⟨p,hp,hp'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ x in 𝓝[>] c, c < x from self_mem_nhdsWithin)).exists
  exact hp'.not_ge (hm p (hc.trans hp') s ⟨hp.1,hp.2.le⟩)

theorem Sweep.top (g : Sweep m) (h : neg m (0,t)) :
    ∃ C > 0, ∃ u, critical (m C) u ∧ (∀ p, 0 < p → ∀ s, low m (p,s) → p ≤ C) := by
  have he := (show ContinuousAt (fun x => (x,t)) (0:ℝ) from
    continuousAt_id.prodMk continuousAt_const).eventually (g.neg_open.eventually_mem
      (show ((0:ℝ),t) ∈ {p | neg m p} from h))
  obtain ⟨a,h₀,ha⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)).exists
  obtain ⟨⟨C,u⟩,hu,hmax⟩ := (g.compact ha).exists_isMaxOn
    ⟨(a,t),le_rfl,h₀.1,h₀.2.le⟩ continuous_fst.continuousOn
  have hc : 0 < C := ha.trans_le hu.1
  have hm (p : ℝ) (_hp : 0 < p) (s : ℝ) (hs : low m (p,s)) : p ≤ C := by
    rcases le_total p a with e|e
    · exact e.trans hu.1
    exact hmax (show (p,s) ∈ band m a from ⟨e,hs⟩)
  have H := g.no_neg_max hm hc
  have hp : live (m C) u := hu.2.1
  have hz := le_antisymm (show E (m C) u ≤ 0 from hu.2.2) (H u hp)
  have hmin : IsLocalMin (E (m C)) u := hp.near.mono fun s hs => hz.trans_le (H s hs)
  exact ⟨C,hc,u,⟨hp,hz,hmin.deriv_eq_zero⟩,hm⟩

end Rotor.DGlobal
end
