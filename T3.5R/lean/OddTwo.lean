import OddCycles

/-! Consequences of the analytic multiplicity bound in the nonnegative
linear-coefficient regime. Two distinct peak zeros force two simple
orbits. A stationary zero exhausts the same bound at a single orbit. -/

open Set T35.SchwarzGlobal
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {s t : ℝ}

theorem pair_exhausts {α : Type} {S : Set α} {x y : α} (hs : S.encard ≤ 2)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : S = {x,y} := by
  have hsub : ({x,y} : Set α) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  symm
  exact (finite_singleton y).insert x |>.eq_of_subset_of_encard_le hsub
    (hs.trans_eq (encard_pair hne).symm)

theorem bound_two (h : Admissible μ) (hc : 0 ≤ μ.c) : (cycleMarks μ).encard ≤ 2 := by
  simpa only [cap,ite_eq_right hc.not_gt] using h.cycles

theorem live.return_zero_of_energy (ht : live μ t) (hz : E μ t = 0) :
    α μ t ∈ returnZeros μ :=
  zero_iff_matched.mpr ((ht.zero.mp hz).symm ▸ ht.right)

theorem zeroth_mark {Γ : Set (ℝ × ℝ)} (hΓ : Orbit μ Γ) :
    (Γ,(0:ℕ)) ∈ cycleMarks μ := ⟨hΓ,by simpa using hΓ.positive_order⟩

/-- Two distinct vanishing energies at one parameter value give exactly
two periodic orbit images, both of analytic order one. -/
theorem two_cycles (h : Admissible μ) (hc : 0 ≤ μ.c)
    (hs : live μ s) (ht : live μ t) (hst : s < t) (ha : E μ s = 0) (hb : E μ t = 0) :
    {Γ | Orbit μ Γ}.encard = 2 ∧ ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 1 := by
  have hbound := bound_two h hc
  have he : {Γ | Orbit μ Γ}.encard = 2 := by
    have hle := (distinct_cycles μ).trans hbound
    rw [orbit_card] at hle ⊢
    have hn := (α_strict μ hs ht hst).ne
    rw [pair_exhausts hle (hs.return_zero_of_energy ha) (ht.return_zero_of_energy hb) hn]
    exact encard_pair hn
  refine ⟨he,?_⟩
  obtain ⟨Γ,Λ,hne,hpair⟩ := encard_eq_two.mp he
  have hg : Orbit μ Γ := by
    change Γ ∈ {X | Orbit μ X}
    rw [hpair]
    simp
  have hl : Orbit μ Λ := by
    change Λ ∈ {X | Orbit μ X}
    rw [hpair]
    simp
  have hm := pair_exhausts hbound (zeroth_mark hg) (zeroth_mark hl)
    (fun e => hne (Prod.mk.inj e).1)
  intro X hX
  apply le_antisymm _ (by simpa using Order.add_one_le_of_lt hX.positive_order)
  by_contra! bad
  have hx : (X,(1:ℕ)) ∈ cycleMarks μ := ⟨hX,by simpa using bad⟩
  rw [hm] at hx
  simp at hx

/-- A peak root and its corresponding positive ordinate have exactly
the same order, measured by the derivative tests at the energy zero. -/
theorem energy_cycle (h : Admissible μ) (ht : live μ t) (hz : E μ t = 0) :
    ∃ Γ, Orbit μ Γ ∧ sectionPoint Γ = α μ t ∧
      multiplicity μ Γ = (weight (E μ) t : ℕ∞) := by
  have he := ht.zero.mp hz
  have hr := ht.return_zero_of_energy hz
  obtain ⟨Γ,hg,hm,_⟩ := (zero_iff_matched.mp hr).close
  have hs := (hg.section_spec.2.2.2 _ ht.α_pos hm).symm
  have hbound := (mark_count μ).le.trans (h.energy_bound.trans (cap_le _))
  refine ⟨Γ,hg,hs,?_⟩
  unfold multiplicity
  rw [hs,order_weight (return_analytic (μ := μ) hr.1) hr.1 hbound,ht.return_weight he]

/-- A stationary energy zero occupies both available multiplicities. -/
theorem single_double (h : Admissible μ) (hc : 0 ≤ μ.c) (ht : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    {Γ | Orbit μ Γ}.encard = 1 ∧ ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 2 := by
  obtain ⟨Γ,hg,_,hm⟩ := energy_cycle h ht hz
  have hmin : 2 ≤ multiplicity μ Γ := by
    rw [hm]
    simp only [weight,ite_eq_left hz,ite_eq_left hd]
    split_ifs <;> norm_num
  have h₁ : (Γ,(1:ℕ)) ∈ cycleMarks μ := ⟨hg,by
    simpa using (show (1 : ℕ∞) < 2 by norm_num).trans_le hmin⟩
  have hpair := pair_exhausts (bound_two h hc) (zeroth_mark hg) h₁ (by simp)
  have hu (Λ) (hl : Orbit μ Λ) : Λ = Γ := by
    have h₀ := zeroth_mark hl
    rw [hpair] at h₀
    simpa using h₀
  have honly : {Λ | Orbit μ Λ} = {Γ} :=
    Set.Subset.antisymm (fun Λ hl => mem_singleton_iff.mpr (hu Λ hl)) (singleton_subset_iff.mpr hg)
  refine ⟨honly ▸ ?_,?_⟩
  · exact encard_singleton _
  intro Λ hl
  rw [hu Λ hl]
  apply le_antisymm _ hmin
  by_contra! bad
  have h₂ : (Γ,(2:ℕ)) ∈ cycleMarks μ := ⟨hg,by simpa using bad⟩
  rw [hpair] at h₂
  simp at h₂

theorem stationary_unique_peak (h : Admissible μ) (hc : 0 ≤ μ.c) (ht : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) (hs : live μ s) (hz' : E μ s = 0) :
    s = t := by
  have hcard := (single_double h hc ht hz hd).1
  rw [orbit_card] at hcard
  exact (α_strict μ).injOn hs ht ((encard_le_one_iff.mp hcard.le) _ _
    (hs.return_zero_of_energy hz') (ht.return_zero_of_energy hz))

theorem stationary_nondegenerate (h : Admissible μ) (hc : 0 ≤ μ.c) (ht : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    deriv (deriv (E μ)) t ≠ 0 := by
  obtain ⟨Γ,hg,_,hm⟩ := energy_cycle h ht hz
  have htwo := (single_double h hc ht hz hd).2 Γ hg
  intro h₂
  rw [hm] at htwo
  simp only [weight,ite_eq_left hz,ite_eq_left hd,ite_eq_left h₂] at htwo
  split at htwo <;> norm_num at htwo

end Rotor.OddOrbit
end
