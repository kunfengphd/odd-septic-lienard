import DCut

/-! Positive fold uniqueness, with the parameter quantifiers global. -/
open Set Filter
open scoped Topology ENat
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

def Fold (m : ℝ → Model) (C : ℝ) := 0 < C ∧ ∃ t, critical (m C) t
def double (μ : Model) := {Γ | Orbit μ Γ}.encard = 1 ∧ ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 2
def twins (μ : Model) := {Γ | Orbit μ Γ}.encard = 2 ∧ ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 1
def noneAt (μ : Model) := {Γ | Orbit μ Γ} = ∅

variable {m : ℝ → Model} {μ : Model} {C c t : ℝ}

theorem none_of_excluded (h : Admissible μ) (hx : ∀ t, live μ t → E μ t ≠ 0) :
    noneAt μ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hΓ
  obtain ⟨s,hs,_,he,_⟩ := h.cycle_zero hΓ
  exact hx s hs ((AnalyticFlow.energy_zero_iff hs).mpr he)

theorem Fold.low (h : Fold m C) : ∃ t, DGlobal.low m (C,t) := by
  obtain ⟨t,ht,he,_⟩ := h.2
  exact ⟨t,ht,he.le⟩

theorem Sweep.fold_iff (g : Sweep m) :
    (∃ C, Fold m C) ↔ ∃ t, neg m (0,t) := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨t,ht⟩ := hC.low
    exact ⟨t,g.descend ht le_rfl hC.1⟩
  · rintro ⟨t,ht⟩
    obtain ⟨C,hC,u,hu,_⟩ := g.top ht
    exact ⟨C,hC,u,hu⟩

theorem Sweep.no_fold (g : Sweep m) (h : ¬ ∃ C, Fold m C) (hc : 0 < c) :
    noneAt (m c) := by
  apply none_of_excluded (g.admissible c)
  intro t ht he
  exact h (g.fold_iff.mpr ⟨t,g.descend (c := c) ⟨ht,he.le⟩ le_rfl hc⟩)

theorem Sweep.at_fold (g : Sweep m) (h : Fold m C) :
    double (m C) ∧ ∃! t, critical (m C) t := by
  obtain ⟨hc,t,hp,hz,hd⟩ := h
  have H := g.admissible C
  have Hc := g.regime C hc.le
  exact ⟨single_double H Hc hp hz hd,t,⟨hp,hz,hd⟩,
    fun _ hs => stationary_unique_peak H Hc hp hz hd hs.1 hs.2.1⟩

theorem Sweep.fold_min (g : Sweep m) (h : Fold m C) (t : ℝ) : ¬ neg m (C,t) := by
  intro hn
  obtain ⟨l,r,hlr,hl,hr,ha,hb,_⟩ := g.pair h.1 hn
  have e := (g.at_fold h).1.1
  rw [(two_cycles (g.admissible C) (g.regime C h.1.le) hl hr hlr ha hb).1] at e
  norm_num at e

theorem Sweep.neg_iff (g : Sweep m) (h : Fold m C) (hc : 0 ≤ c) :
    (∃ t, neg m (c,t)) ↔ c < C := by
  constructor
  · rintro ⟨t,ht⟩
    rcases lt_trichotomy c C with a|a|a
    · exact a
    · subst c
      exact (g.fold_min h t ht).elim
    exact (g.fold_min h t (g.descend (c := c) ⟨ht.1,ht.2.le⟩ h.1.le a)).elim
  · intro e
    obtain ⟨u,hu⟩ := h.low
    exact ⟨u,g.descend hu hc e⟩

theorem Sweep.bound (g : Sweep m) (h : Fold m C) (hl : low m (c,t)) : c ≤ C := by
  exact le_of_not_gt fun a => g.fold_min h t (g.descend hl h.1.le a)

theorem Sweep.unique (g : Sweep m) (h : Fold m C) (h' : Fold m c) : c = C := by
  obtain ⟨t,ht⟩ := h.low
  obtain ⟨s,hs⟩ := h'.low
  exact le_antisymm (g.bound h hs) (g.bound h' ht)

theorem Sweep.above (g : Sweep m) (h : Fold m C) (hc : C < c) :
    noneAt (m c) := by
  apply none_of_excluded (g.admissible c)
  intro t ht he
  exact hc.not_ge (g.bound h (t := t) ⟨ht,he.le⟩)

theorem Sweep.under (g : Sweep m) (h : Fold m C) (hc : 0 < c) (hc' : c < C) :
    twins (m c) ∧ DGlobal.pair (m c) := by
  obtain ⟨u,hu⟩ := (g.neg_iff h hc.le).mpr hc'
  refine ⟨?_,g.pair hc hu⟩
  obtain ⟨l,r,hlr,hl,hr,ha,hb,_⟩ := g.pair hc hu
  exact two_cycles (g.admissible c) (g.regime c hc.le) hl hr hlr ha hb

end Rotor.DGlobal
end
