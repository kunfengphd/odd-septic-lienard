import BasinHalf

/-! Global iteration on the positive half-section. A missing next hit
is an alternative to an infinite sequence converging to the origin. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {u p q t : ℝ}

def Fades (μ : Model) (u : ℝ) := Ends μ u ∨ Keeps μ u 0

def TwoBasins (μ : Model) :=
  ∃ p q, p < q ∧ p ∈ returnZeros μ ∧ q ∈ returnZeros μ ∧
    (∀ u ∈ Ioo 0 p, Fades μ u) ∧ (∀ u > p, Keeps μ u q)

def OneBasin (μ : Model) :=
  ∃ p ∈ returnZeros μ, (∀ u ∈ Ioo 0 p, Fades μ u) ∧ (∀ u > p, Keeps μ u p)

theorem self_keeps (hp : p ∈ returnZeros μ) : Keeps μ p p := by
  have ha := right_next.mp (zero_iff_matched.mp hp)
  have he : visits μ p = fun _ => p := by
    funext i
    induction i with
    | zero => rfl
    | succ n ih => rw [visits_succ,ih,ha.2]
  unfold Keeps
  rw [he]
  exact ⟨fun _ => ha.1,tendsto_const_nhds⟩

theorem fades_of_decrease (h : coeff μ) (hc : 0 < μ.c) (_hu : 0 < u)
    (hd : ∀ s ∈ starts μ, s ≤ u → nextHit μ s < s) : Fades μ u := by
  rcases visits_split μ u with he|hw
  · exact Or.inl he
  obtain ⟨p,hp,_,hl,hz⟩ := falling h hc hw (hd _ (hw 0) le_rfl)
  rcases hz with rfl|hz
  · exact Or.inr hp
  have hf := right_next.mp (zero_iff_matched.mp hz)
  exact ((hd p hf.1 hl.le).ne hf.2).elim

theorem down_to_fixed (h : coeff μ) (hc : 0 < μ.c) (hp : p ∈ returnZeros μ)
    (hd : ∀ s ∈ starts μ, p < s → nextHit μ s < s)
    (hu : p < u) : Keeps μ u p := by
  have hf := right_next.mp (zero_iff_matched.mp hp)
  have hi (i : ℕ) : p < visits μ u i := by
    induction i with
    | zero => exact hu
    | succ n ih =>
      rw [visits_succ]
      exact hf.2.symm.trans_lt (next_strict μ hf.1 (starts_mono h hc.le hf.1 ih.le) ih)
  have hw (i) := starts_mono h hc.le hf.1 (hi i).le
  obtain ⟨z,hz,_,_,hg⟩ := falling h hc hw (hd u (hw 0) hu)
  have he := ge_of_tendsto hz.2 (Eventually.of_forall fun i => (hi i).le)
  rcases he.eq_or_lt with he|he
  · exact he.symm ▸ hz
  have hp' := (pos_start hf.1).trans he
  have hk := right_next.mp (zero_iff_matched.mp (hg.resolve_left hp'.ne'))
  exact ((hd z hk.1 he).ne hk.2).elim

theorem two_basins (h : coeff μ) (hc : 0 < μ.c) (hp : p ∈ returnZeros μ)
    (hq : q ∈ returnZeros μ) (hpq : p < q)
    (hd : ∀ s ∈ starts μ, (s < p → nextHit μ s < s) ∧
      (p < s → s < q → s < nextHit μ s) ∧ (q < s → nextHit μ s < s)) :
    TwoBasins μ := by
  refine ⟨p,q,hpq,hp,hq,fun u hu =>
    fades_of_decrease h hc hu.1 (fun s hs he => (hd _ hs).1 (he.trans_lt hu.2)),?_⟩
  intro u hu
  rcases lt_trichotomy u q with e|e|e
  · have hs := starts_mono h hc.le hp.1.1 hu.le
    obtain ⟨z,hz,hz',hle,hf⟩ := rising h hc hs ((hd _ hs).2.1 hu e) hq e
    have he := hle.eq_or_lt.resolve_right fun hlt =>
      ((hd z hf.1.1).2.1 (hu.trans hz') hlt).ne' (right_next.mp (zero_iff_matched.mp hf)).2
    exact he ▸ hz
  · subst u
    exact self_keeps hq
  exact down_to_fixed h hc hq (fun _ hs => (hd _ hs).2.2) e

theorem positive_closes (hp : live μ t) (he : 0 < E μ t) :
    nextHit μ (α μ t) < α μ t := by
  rw [hp.next]
  have hene : E μ t = (α μ t ^ 2 - β μ t ^ 2) / 2 := by
    unfold E OddAxis.D AnalyticFlow.energy α β
    rw [neg_sq]
  rw [hene] at he
  nlinarith [hp.β_pos,hp.α_pos]

theorem down_outside (_h : coeff μ) (_hc : 0 < μ.c) (hn : ¬ (∃ t, live μ t ∧ E μ t < 0))
    (hu : u ∈ starts μ) (hz : u ∉ returnZeros μ) : nextHit μ u < u := by
  rw [starts_eq_range] at hu
  obtain ⟨s,hs,rfl⟩ := hu
  change live μ s at hs
  apply positive_closes hs
  exact lt_of_not_ge fun e => e.eq_or_lt.elim
    (fun he => hz (hs.return_zero_of_energy he)) fun he => hn ⟨s,hs,he⟩

theorem empty_basin (h : coeff μ) (hc : 0 < μ.c) (he : noneAt μ) :
    ∀ u > 0, Fades μ u := by
  have hg : Sweep (OddRotate.vary μ) := h.cSweep
  have hn : ¬ ∃ t, live μ t ∧ E μ t < 0 := by
    rintro ⟨t,ht,hv⟩
    obtain ⟨l,r,hlr,hl,hr,hl',hr',_⟩ := hg.pair hc (t := t) ⟨ht,hv⟩
    obtain ⟨Γ,hΓ,_⟩ := energy_cycle h.adm hl hl'
    exact Set.eq_empty_iff_forall_notMem.mp he Γ hΓ
  intro u hu
  apply fades_of_decrease h hc hu
  intro s hs _
  apply down_outside h hc hn hs
  intro hz
  obtain ⟨Γ,hΓ,_⟩ := (zero_iff_matched.mp hz).close
  exact Set.eq_empty_iff_forall_notMem.mp he Γ hΓ

theorem double_basin (h : coeff μ) (hc : 0 < μ.c) (ht : critical μ t) :
    OneBasin μ := by
  have hf : Fold (OddRotate.vary μ) μ.c := ⟨hc,t,ht⟩
  have hn : ¬ ∃ t, live μ t ∧ E μ t < 0 := by
    rintro ⟨s,hs⟩
    exact h.cSweep.fold_min hf s hs
  have hz := ht.1.return_zero_of_energy ht.2.1
  have hd (s) (hs : s ∈ starts μ) (he : s ≠ α μ t) : nextHit μ s < s := by
    apply down_outside h hc hn hs
    intro hr
    have hv := (single_double h.adm hc.le ht.1 ht.2.1 ht.2.2).1
    rw [orbit_card] at hv
    exact he (encard_le_one_iff.mp hv.le _ _ hr hz)
  exact ⟨_,hz,fun _ hu => fades_of_decrease h hc hu.1
    (fun _ hs hi => hd _ hs (hi.trans_lt hu.2).ne),
    fun _ hu => down_to_fixed h hc hz (fun _ hs hi => hd _ hs hi.ne') hu⟩

end Rotor.DGlobal
end
