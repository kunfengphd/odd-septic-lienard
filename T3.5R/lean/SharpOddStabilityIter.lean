import SharpOddStability

/-! Local dynamics under *actual* first returns. Restricting the
iterates to returnDomain makes return_path available at every step. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit
variable {μ : Model} {t : ℝ}

def sectionStep (μ : Model) := nextHit μ ∘ nextHit μ

def Attracting (μ : Model) (p : ℝ) : Prop :=
  ∃ δ > 0, ∀ u : ℝ, dist u p < δ →
    (∀ n : ℕ, (sectionStep μ)^[n] u ∈ returnDomain μ ∧ dist ((sectionStep μ)^[n] u) p ≤ dist u p) ∧
    Tendsto (fun n : ℕ => (sectionStep μ)^[n] u) atTop (𝓝 p)

def Repelling (μ : Model) (p : ℝ) : Prop :=
  ∃ δ > 0, ∀ u : ℝ, u ≠ p → dist u p < δ → ∃ n : ℕ, 0 < n ∧
    (∀ k < n, (sectionStep μ)^[k] u ∈ returnDomain μ ∧ dist ((sectionStep μ)^[k] u) p < δ) ∧
    δ ≤ dist ((sectionStep μ)^[n] u) p

theorem live.step_bounds (hp : live μ t) (he : E μ t = 0) {a b : ℝ}
    (ha : a < Rotor.OddOrbit.multiplier μ t) (hb : Rotor.OddOrbit.multiplier μ t < b) :
    ∃ δ > 0, ∀ u : ℝ, dist u (α μ t) < δ →
      u ∈ returnDomain μ ∧
      a * dist u (α μ t) ≤ dist (sectionStep μ u) (α μ t) ∧
      dist (sectionStep μ u) (α μ t) ≤ b * dist u (α μ t) := by
  obtain ⟨hdom,hfix,hd⟩ := hp.return_data he
  have hD : HasDerivAt (sectionStep μ) (Rotor.OddOrbit.multiplier μ t) (α μ t) := hd.differentiableAt.hasDerivAt
  have hq := hD.tendsto_slope.abs
  have hpos : 0 < Rotor.OddOrbit.multiplier μ t := by
    unfold Rotor.OddOrbit.multiplier
    rw [hd.deriv]
    exact pow_pos (div_pos hp.β_deriv hp.α_deriv) 2
  rw [abs_of_pos hpos] at hq
  have hnear := eventually_nhdsWithin_iff.mp (hq.eventually (Ioo_mem_nhds ha hb))
  refine Metric.eventually_nhds_iff.mp ?_
  filter_upwards [(returnDomain_open μ).eventually_mem hdom,hnear] with u hu hr
  refine ⟨hu, ?_⟩
  by_cases h : u = α μ t
  · change sectionStep μ (α μ t) = α μ t at hfix
    simp [h, hfix]
  have hn := hr h
  change |slope (sectionStep μ) (α μ t) u| ∈ Ioo a b at hn
  change sectionStep μ (α μ t) = α μ t at hfix
  rw [slope_def_field, hfix, abs_div, ← Real.dist_eq, ← Real.dist_eq] at hn
  exact ⟨((lt_div_iff₀ (dist_pos.mpr h)).mp hn.1).le,
    ((div_lt_iff₀ (dist_pos.mpr h)).mp hn.2).le⟩

theorem live.attracting (hp : live μ t) (he : E μ t = 0) (hd : 0 < deriv (E μ) t) :
    Attracting μ (α μ t) := by
  obtain ⟨hr,hr'⟩ := (hp.multiplier he).1.mp hd
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  have hq0 := hr.trans hq
  obtain ⟨δ,hδ,step⟩ := hp.step_bounds he hr hq
  refine ⟨δ,hδ,fun u hu => ?_⟩
  let x (n : ℕ) := (sectionStep μ)^[n] u
  let p := α μ t
  have distx (n : ℕ) : dist (x n) p ≤ q ^ n * dist u p ∧ dist (x n) p ≤ dist u p := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have bound := (step (x n) (lt_of_le_of_lt ih.2 hu)).2.2
      have next : x (n+1) = sectionStep μ (x n) := Function.iterate_succ_apply' _ _ _
      rw [next,pow_succ',mul_assoc]
      exact ⟨bound.trans (mul_le_mul_of_nonneg_left ih.1 hq0.le),
        bound.trans ((mul_le_of_le_one_left dist_nonneg hq'.le).trans ih.2)⟩
  refine ⟨fun n => ⟨(step _ (lt_of_le_of_lt (distx n).2 hu)).1, (distx n).2⟩, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (distx n).1) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq').mul_const (dist u p)

theorem live.repelling (hp : live μ t) (he : E μ t = 0) (hd : deriv (E μ) t < 0) :
    Repelling μ (α μ t) := by
  have hr := (hp.multiplier he).2.1.mp hd
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have hq0 := zero_lt_one.trans hq
  obtain ⟨δ,hδ,step⟩ := hp.step_bounds he hq' (lt_add_one _)
  refine ⟨δ,hδ,fun u hn hu => ?_⟩
  let x (n : ℕ) := (sectionStep μ)^[n] u
  let p := α μ t
  have leave : ∃ n : ℕ, δ ≤ dist (x n) p := by
    by_contra! keep
    have distx (n : ℕ) : q ^ n * dist u p ≤ dist (x n) p := by
      induction n with
      | zero => simp [x]
      | succ n ih =>
        have next : x (n+1) = sectionStep μ (x n) := Function.iterate_succ_apply' _ _ _
        rw [next,pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hq0.le).trans (step _ (keep n)).2.1
    have hlim := (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const (dist_pos.mpr hn)
    obtain ⟨n,h⟩ := (hlim.eventually (eventually_ge_atTop δ)).exists
    exact (keep n).not_ge (h.trans (distx n))
  classical
  refine ⟨Nat.find leave, ?_, ?_, Nat.find_spec leave⟩
  · exact Nat.pos_of_ne_zero (fun h => hu.not_ge (by simpa [h,x,p] using Nat.find_spec leave))
  intro k hk
  have h := lt_of_not_ge (Nat.find_min leave hk)
  exact ⟨(step _ h).1,h⟩

end Rotor.OddOrbit
