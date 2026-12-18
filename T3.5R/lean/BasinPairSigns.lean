import DTheorem
import BasinUp

/-! Signs for the actual half return at every starting ordinate. An
initial ordinate need not be in the domain of a *second* crossing. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {u l r : ℝ} {f : ℝ → ℝ} {μ : Model}

theorem positive_from_left (hlr : l < r) (h : ∀ᶠ x in 𝓝[>] l, 0 < f x)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Ioc l r, f x ≠ 0) : 0 < f r := by
  obtain ⟨x,hx,hp⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hlr)).and h).exists
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hx.2.le
    (hc.mono (Icc_subset_Icc_left hx.1.le)) (show (0:ℝ) ∈ Icc (f r) (f x) from ⟨he,hp.le⟩)
  exact hn _ ⟨hx.1.trans_le hy.1,hy.2⟩ hy'

theorem positive_from_right (hlr : l < r) (h : ∀ᶠ x in 𝓝[<] r, 0 < f x)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Ico l r, f x ≠ 0) : 0 < f l := by
  obtain ⟨x,hx,hp⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hlr)).and h).exists
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx.1.le
    (hc.mono (Icc_subset_Icc_right hx.2.le)) (show (0:ℝ) ∈ Icc (f l) (f x) from ⟨he,hp.le⟩)
  exact hn _ ⟨hy.1,hy.2.trans_lt hx.2⟩ hy'

theorem between_live (hl : live μ l) (hr : live μ r) :
    ContinuousOn (E μ) (Icc l r) :=
  fun _ hx => (live.energy_analytic (μ := μ)
    ((live_interval μ).out hl hr hx)).continuousAt.continuousWithinAt

theorem sign_next (ht : live μ u) :
    (0 < E μ u → nextHit μ (α μ u) < α μ u) ∧
    (E μ u < 0 → α μ u < nextHit μ (α μ u)) := by
  have e : E μ u = (α μ u ^ 2 - β μ u ^ 2)/2 := by
    unfold E OddAxis.D AnalyticFlow.energy α β
    rw [neg_sq]
  rw [ht.next,e]
  constructor <;> intro h <;> nlinarith [ht.α_pos,ht.β_pos]

theorem pair_signs (h : coeff μ) (hc : 0 < μ.c) (hp : pair μ) :
    ∃ l r, l < r ∧ l ∈ returnZeros μ ∧ r ∈ returnZeros μ ∧
      ∀ u ∈ starts μ, (u < l → nextHit μ u < u) ∧
        (l < u → u < r → u < nextHit μ u) ∧ (r < u → nextHit μ u < u) := by
  obtain ⟨a,b,hab,ha,hb,ea,eb,da,db⟩ := hp
  have la := ha.return_zero_of_energy ea
  have lb := hb.return_zero_of_energy eb
  have hlt := α_strict μ ha hb hab
  have hi := (distinct_cycles μ).trans (bound_two h.adm hc.le)
  rw [orbit_card] at hi
  have hpair := pair_exhausts hi la lb hlt.ne
  have only (s : ℝ) (hs : live μ s) (hz : E μ s = 0) : s = a ∨ s = b := by
    have e := hs.return_zero_of_energy hz
    rw [hpair] at e
    rcases e with e|e
    · exact Or.inl ((α_strict μ).injOn hs ha e)
    · exact Or.inr ((α_strict μ).injOn hs hb e)
  have hneg : 0 < deriv (-(E μ)) a := by
    rw [ha.energy_analytic.differentiableAt.hasDerivAt.neg.deriv]
    exact neg_pos.mpr da
  have sa := signs (f := -(E μ)) (by simp [ea]) hneg
  have sb := signs eb db
  refine ⟨α μ a,α μ b,hlt,la,lb,?_⟩
  intro u hu
  rw [starts_eq_range] at hu
  obtain ⟨t,ht,rfl⟩ := hu
  have ht' : live μ t := ht
  obtain ⟨pos,neg⟩ := sign_next ht'
  rw [(α_strict μ).lt_iff_lt ht ha,(α_strict μ).lt_iff_lt ha ht,
    (α_strict μ).lt_iff_lt ht hb,(α_strict μ).lt_iff_lt hb ht]
  refine ⟨fun hta => pos ?_,fun hat htb => neg ?_,fun hbt => pos ?_⟩
  · apply positive_from_right hta (by simpa only [Pi.neg_apply,neg_lt_zero] using sa.1)
      (between_live ht' ha)
    intro s hs hz
    rcases only s ((live_interval μ).out ht' ha (Ico_subset_Icc_self hs)) hz with he|he
    · exact hs.2.ne he
    · exact (hs.2.trans hab).ne he
  · have ne : 0 < (-(E μ)) t := by
      apply positive_from_left hat sa.2 (between_live ha ht').neg
      intro s hs hz
      have ez : E μ s = 0 := neg_eq_zero.mp hz
      rcases only s ((live_interval μ).out ha ht' (Ioc_subset_Icc_self hs)) ez with he|he
      · exact hs.1.ne' he
      · exact (hs.2.trans_lt htb).ne he
    exact neg_pos.mp ne
  · apply positive_from_left hbt sb.2 (between_live hb ht')
    intro s hs hz
    rcases only s ((live_interval μ).out hb ht' (Ioc_subset_Icc_self hs)) hz with he|he
    · exact (hab.trans hs.1).ne' he
    · exact hs.1.ne' he

end Rotor.DGlobal
