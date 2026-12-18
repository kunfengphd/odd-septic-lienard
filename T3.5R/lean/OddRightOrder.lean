import OddRealized

/-! Order of the two axis maps and of the half-return. The sign of each
derivative is inherited from the orientation of the time-height map. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

def α (μ : Model) (t : ℝ) := upper μ.tail (knobs μ,t)
def β (μ : Model) (t : ℝ) := -lower μ.tail (knobs μ,t)
def starts (μ : Model) := {u | ∃ v, Right μ u v}
def nextHit (μ : Model) (u : ℝ) := Classical.epsilon (Right μ u)

variable {μ : Model} {u v u' v' t : ℝ}

theorem live.α_pos (h : live μ t) : 0 < α μ t := (endpoints h).1

theorem live.β_pos (h : live μ t) : 0 < β μ t := neg_pos.mpr (endpoints h).2.1

theorem live.α_analytic (h : live μ t) : AnalyticAt ℝ (α μ) t :=
  OddAxis.slice (endpoints h).2.2.1

theorem live.β_analytic (h : live μ t) : AnalyticAt ℝ (β μ) t :=
  (OddAxis.slice (endpoints h).2.2.2.1).neg

theorem live.α_deriv (h : live μ t) : 0 < deriv (α μ) t := by
  have hp : 0 < α μ t * deriv (α μ) t := (OddAxis.regular h).1.pos
  by_contra! hn
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos h.α_pos.le hn)

theorem live.β_deriv (h : live μ t) : 0 < deriv (β μ) t := by
  let f := fun z => lower μ.tail (knobs μ,z)
  have hp : 0 < f t * deriv f t := (OddAxis.regular h).2.1.pos
  have hn : f t < 0 := (endpoints h).2.1
  have hd : HasDerivAt (β μ) (-deriv f t) t :=
    (OddAxis.slice (endpoints h).2.2.2.1).differentiableAt.hasDerivAt.neg
  rw [hd.deriv,neg_pos]
  by_contra! he
  exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le he)

theorem strict_of_live {g : ℝ → ℝ}
    (ha : ∀ t, live μ t → AnalyticAt ℝ g t)
    (hp : ∀ t, live μ t → 0 < deriv g t) : StrictMonoOn g {t | live μ t} := by
  intro a ha' b hb' h
  have he : Icc a b ⊆ {t | live μ t} := (live_interval μ).out ha' hb'
  have hm : StrictMonoOn g (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun j hj => (ha _ (he hj)).continuousAt.continuousWithinAt)
    exact fun j hj => hp _ (he (interior_subset hj))
  exact hm (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem α_strict (μ : Model) : StrictMonoOn (α μ) {t | live μ t} :=
  strict_of_live (fun _ h => h.α_analytic) fun _ h => h.α_deriv

theorem β_strict (μ : Model) : StrictMonoOn (β μ) {t | live μ t} :=
  strict_of_live (fun _ h => h.β_analytic) fun _ h => h.β_deriv

theorem live.right (h : live μ t) : Right μ (α μ t) (β μ t) :=
  Right.iff_live.mpr ⟨t,h,rfl,rfl⟩

theorem Right.ordered (h : Right μ u v) (h' : Right μ u' v') : u < u' ↔ v < v' := by
  obtain ⟨s,hs,rfl,rfl⟩ := Right.iff_live.mp h
  obtain ⟨t,ht,rfl,rfl⟩ := Right.iff_live.mp h'
  exact ((α_strict μ).lt_iff_lt hs ht).trans ((β_strict μ).lt_iff_lt hs ht).symm

theorem Right.unique (h : Right μ u v) (h' : Right μ u v') : v = v' := by
  rcases lt_trichotomy v v' with ho|ho|ho
  · exact (lt_irrefl u ((h.ordered h').mpr ho)).elim
  · exact ho
  · exact (lt_irrefl u ((h'.ordered h).mpr ho)).elim

theorem right_next : Right μ u v ↔ u ∈ starts μ ∧ nextHit μ u = v := by
  constructor
  · intro h
    have h' : Right μ u (nextHit μ u) := Classical.epsilon_spec (p := Right μ u) ⟨v,h⟩
    exact ⟨⟨v,h⟩,h'.unique h⟩
  · rintro ⟨h,rfl⟩
    exact Classical.epsilon_spec (p := Right μ u) h

theorem next_strict (μ : Model) : StrictMonoOn (nextHit μ) (starts μ) := by
  intro a ha b hb hab
  have h₁ : Right μ a (nextHit μ a) := right_next.mpr ⟨ha,rfl⟩
  have h₂ : Right μ b (nextHit μ b) := right_next.mpr ⟨hb,rfl⟩
  exact (h₁.ordered h₂).mp hab

theorem live.next (h : live μ t) : nextHit μ (α μ t) = β μ t :=
  (right_next.mp h.right).2

theorem live.start (h : live μ t) : α μ t ∈ starts μ :=
  (right_next.mp h.right).1

theorem starts_eq_range (μ : Model) : starts μ = α μ '' {t | live μ t} := by
  ext u
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨t,ht,hu,_⟩ := Right.iff_live.mp h
    exact ⟨t,ht,hu⟩
  · rintro ⟨t,ht,rfl⟩
    exact live.start ht

end Rotor.OddOrbit
end
