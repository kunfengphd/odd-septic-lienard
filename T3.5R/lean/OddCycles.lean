import OddOrigin
import OddPeriodic

/-! Counting images of nonconstant periodic solutions of the given ODE.
Each image has exactly one positive axis ordinate. We count that orbit
once for each index below the analytic order of its return displacement. -/
open Set Rotor.AnalyticFlow T35.SchwarzGlobal
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {s : ℝ} {Γ : Set (ℝ × ℝ)}

def sectionPoint (Γ : Set (ℝ × ℝ)) : ℝ := Classical.epsilon (fun s => 0 < s ∧ (0,s) ∈ Γ)

theorem Orbit.section_spec (h : Orbit μ Γ) :
    sectionPoint Γ ∈ returnZeros μ ∧ 0 < sectionPoint Γ ∧ (0,sectionPoint Γ) ∈ Γ ∧
    ∀ z > 0, (0,z) ∈ Γ → z = sectionPoint Γ := by
  obtain ⟨u,hu,hp,hg,_,hs⟩ := h.hits
  have hf : 0 < sectionPoint Γ ∧ (0,sectionPoint Γ) ∈ Γ :=
    Classical.epsilon_spec (p := fun z => 0 < z ∧ (0,z) ∈ Γ) ⟨u,hp,hg⟩
  have he : sectionPoint Γ = u := (hs _ hf.2).resolve_right (by linarith [hf.1])
  rw [he]
  exact ⟨hu,hp,hg,fun z hz hm => (hs z hm).resolve_right (by linarith)⟩

def multiplicity (μ : Model) (Γ : Set (ℝ × ℝ)) : ℕ∞ :=
  analyticOrderAt (Δ μ) (sectionPoint Γ)

def cycleMarks (μ : Model) : Set (Set (ℝ × ℝ) × ℕ) :=
  {q | Orbit μ q.1 ∧ (q.2 : ℕ∞) < multiplicity μ q.1}

def orbitLabel (q : Set (ℝ × ℝ) × ℕ) : ℝ ×ₗ ℕ := toLex (sectionPoint q.1,q.2)

theorem Orbit.positive_order (h : Orbit μ Γ) : 0 < multiplicity μ Γ := by
  have hs := h.section_spec.1
  exact pos_of_ne_zero ((return_analytic (μ := μ) hs.1).analyticOrderAt_ne_zero.mpr hs.2)

theorem cycle_image (μ : Model) :
    orbitLabel '' cycleMarks μ = orders (Δ μ) (twoHits μ) := by
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨hq.1.section_spec.1.1,hq.2⟩
  · intro p hp
    have hn : analyticOrderAt (Δ μ) (ofLex p).1 ≠ 0 :=
      (lt_of_le_of_lt zero_le hp.2).ne'
    have hz := (return_analytic (μ := μ) hp.1).analyticOrderAt_ne_zero.mp hn
    have h := zero_iff_matched.mp (show (ofLex p).1 ∈ returnZeros μ from ⟨hp.1,hz⟩)
    obtain ⟨Γ,hg,hs,_⟩ := h.close
    have he := hg.section_spec.2.2.2 _ h.top hs
    refine ⟨(Γ,(ofLex p).2),⟨hg,?_⟩,?_⟩
    · change ((ofLex p).2 : ℕ∞) < analyticOrderAt (Δ μ) (sectionPoint Γ)
      rw [← he]
      exact hp.2
    · change toLex (sectionPoint Γ,(ofLex p).2) = p
      rw [← he]
      rfl

theorem cycle_count (μ : Model) :
    (cycleMarks μ).encard = (orders (Δ μ) (twoHits μ)).encard := by
  rw [← cycle_image]
  symm
  apply InjOn.encard_image
  rintro ⟨Γ,i⟩ h ⟨Λ,j⟩ g he
  have hΓ : Orbit μ Γ := h.1
  have hΛ : Orbit μ Λ := g.1
  have hs : (sectionPoint Γ,i) = (sectionPoint Λ,j) := congrArg ofLex he
  obtain ⟨hx,hy⟩ := Prod.mk.inj hs
  exact Prod.ext (hΓ.common hΛ hΓ.section_spec.2.2.1
    (by rw [hx]; exact hΛ.section_spec.2.2.1)) hy

theorem distinct_cycles (μ : Model) :
    {Γ | Orbit μ Γ}.encard ≤ (cycleMarks μ).encard := by
  apply encard_le_encard_of_injOn (f := fun Γ => (Γ,(0:ℕ)))
  · intro Γ h
    exact ⟨h,by simpa using Orbit.positive_order h⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).1

theorem Admissible.cycles (h : Admissible μ) :
    (cycleMarks μ).encard ≤ cap μ.c :=
  (cycle_count μ).le.trans h.return_count

theorem Admissible.cycle_zero (h : Admissible μ) (ho : Orbit μ Γ) :
    ∃ t, live μ t ∧ α μ t = sectionPoint Γ ∧ axisGap μ t = 0 ∧
      multiplicity μ Γ = analyticOrderAt (axisGap μ) t := by
  obtain ⟨t,ht,ha,hb⟩ := Right.iff_live.mp (zero_iff_matched.mp ho.section_spec.1)
  have he : α μ t = β μ t := ha.trans hb.symm
  have hz : axisGap μ t = 0 := (AnalyticFlow.energy_zero_iff ht).mp (ht.zero.mpr he)
  refine ⟨t,ht,ha,hz,?_⟩
  unfold multiplicity
  rw [← show α μ t = sectionPoint Γ from ha]
  exact h.order_at_cycle ht hz

theorem Admissible.no_cycles (h : Admissible μ) (ha : 0 ≤ μ.a) (hb : 0 ≤ μ.b)
    (hc : 0 ≤ μ.c) : {Γ | Orbit μ Γ} = ∅ := by
  have he : marks (E μ) {s | live μ s} = ∅ := orthant_empty h.1 h.2 ha hb hc
  apply Set.encard_eq_zero.mp
  apply le_antisymm _ zero_le
  refine (distinct_cycles μ).trans ?_
  rw [cycle_count,order_count (h.energy_bound.trans (cap_le _)),he,encard_empty]

/-- Direct parameter-level form. The count uses the images of solutions,
so that different time origins of a cycle contribute only once. -/
theorem global_cycles {l : Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε) (hs : ∀ z > 0, 0 ≤ OddJet.P₃ ((N,d)::l) z) (a b c : ℝ) :
    let m : Model := ⟨(N,d)::l,ε,a,b,c,hε,hs⟩
    {Γ | Orbit m Γ}.encard ≤ (cycleMarks m).encard ∧
    (cycleMarks m).encard ≤ if c < 0 then 3 else 2 := by
  let m : Model := ⟨(N,d)::l,ε,a,b,c,hε,hs⟩
  exact ⟨distinct_cycles m,(admissible_cons (μ := m) rfl hN hd hl).cycles⟩

end Rotor.OddOrbit
end
