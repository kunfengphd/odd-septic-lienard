import SharpOddSigns

/-! Alternating tests by successive perturbations in descending degree.
The specified tail and strength are unchanged, even when its first
nonzero term has degree greater than seven. -/
open Set Filter Rotor.OddOrbit
open scoped Topology
noncomputable section
namespace Rotor.OddSharp

variable {μ : Model} {a b c d σ r s t u : ℝ}

theorem varying_a (h : test (adjust μ 0 0 0) t σ) :
    ∀ᶠ a in 𝓝 (0:ℝ), test (adjust μ a 0 0) t σ :=
  persist (μ := μ) (A := id) (B := fun _ => 0) (C := fun _ => 0)
    continuousAt_id continuousAt_const continuousAt_const h

theorem varying_b (h : test (adjust μ a 0 0) t σ) :
    ∀ᶠ b in 𝓝 (0:ℝ), test (adjust μ a b 0) t σ :=
  persist (μ := μ) (A := fun _ => a) (B := id) (C := fun _ => 0)
    continuousAt_const continuousAt_id continuousAt_const h

theorem varying_c (h : test (adjust μ a b 0) t σ) :
    ∀ᶠ c in 𝓝 (0:ℝ), test (adjust μ a b c) t σ :=
  persist (μ := μ) (A := fun _ => a) (B := fun _ => b) (C := id)
    continuousAt_const continuousAt_const continuousAt_id h

def ThreeTests (μ : Model) (s t u : ℝ) : Prop :=
  test μ s 1 ∧ test μ t (-1) ∧ test μ u 1

theorem three_tests (h : Admissible μ) (hd : 0 < d) :
    ∃ a ∈ Ioo (-d) 0, ∃ b ∈ Ioo 0 d, ∃ s t u, 0 < s ∧ s < t ∧ t < u ∧ u < d ∧
      ∀ᶠ c in 𝓝 (0:ℝ), |μ.ε*c| < 2 ∧ ThreeTests (adjust μ a b c) s t u := by
  obtain ⟨u,hu,hud⟩ := exists_between hd
  have hf := varying_a (positive_start h hu)
  obtain ⟨a,ha,hu'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (neg_neg_of_pos hd))).and
    (hf.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t,ht,ht'⟩ := negative_a h ha.2 hu
  have hg := (varying_b ht').and (varying_b hu')
  obtain ⟨b,hb,ht'',hu''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and
    (hg.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨s,hs,hs'⟩ := positive_b h a hb.1 ht.1
  refine ⟨a,ha,b,hb,s,t,u,hs.1,hs.2,ht.2,hud,?_⟩
  have hc : Continuous (fun c : ℝ => |μ.ε*c|) := by fun_prop
  have he : ∀ᶠ c in 𝓝 (0:ℝ), |μ.ε*c| < 2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num : |μ.ε*(0:ℝ)| < 2))
  exact he.and ((varying_c hs').and ((varying_c ht'').and (varying_c hu'')))

theorem four_tests (h : Admissible μ) (hd : 0 < d) :
    ∃ a ∈ Ioo (-d) 0, ∃ b ∈ Ioo 0 d, ∃ c ∈ Ioo (-d) 0, ∃ r s t u,
       0 < r ∧ r < s ∧ s < t ∧ t < u ∧ u < d ∧
       test (adjust μ a b c) r (-1) ∧ ThreeTests (adjust μ a b c) s t u := by
  obtain ⟨a,ha,b,hb,s,t,u,hs,hst,htu,hud,hc⟩ := three_tests h hd
  obtain ⟨c,he,hc',H⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (neg_neg_of_pos hd))).and
    (hc.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r,hr,hr'⟩ := negative_c h a b he.2 hc' hs
  exact ⟨a,ha,b,hb,c,he,r,s,t,u,hr.1,hr.2,hst,htu,hud,hr',H⟩

theorem crossing (hx : test μ r σ) (hy : test μ s (-σ)) (hrs : r < s) :
    ∃ t ∈ Ioo r s, live μ t ∧ E μ t = 0 := by
  have hm : ContinuousOn (fun j => σ * E μ j) (Icc r s) :=
    fun _ hj => (continuousAt_const.mul (live.energy_analytic
      (μ := μ) ((live_interval μ).out hx.1 hy.1 hj)).continuousAt).continuousWithinAt
  have hneg : σ * E μ s < 0 := by simpa using hy.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hrs.le hm
    (show (0:ℝ) ∈ Icc (σ * E μ s) (σ * E μ r) from ⟨hneg.le,hx.2.le⟩)
  have hσ : σ ≠ 0 := left_ne_zero_of_mul hx.2.ne'
  have hh : t ∈ Ioo r s := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hx.2.ne' he
    · rintro rfl
      exact hneg.ne he
  exact ⟨t,hh,(live_interval μ).out hx.1 hy.1 ht,(mul_eq_zero.mp he).resolve_left hσ⟩

theorem three_zeros (hr : test μ r (-1)) (h : ThreeTests μ s t u)
    (hrs : r < s) (hst : s < t) (htu : t < u) :
    ∃ i ∈ Ioo r s, ∃ j ∈ Ioo s t, ∃ k ∈ Ioo t u,
      live μ i ∧ E μ i = 0 ∧ live μ j ∧ E μ j = 0 ∧ live μ k ∧ E μ k = 0 := by
  obtain ⟨hs,ht,hu⟩ := h
  obtain ⟨i,hi,li,ei⟩ := crossing hr (by simpa using hs) hrs
  obtain ⟨j,hj,lj,ej⟩ := crossing hs ht hst
  obtain ⟨k,hk,lk,ek⟩ := crossing ht (by simpa using hu) htu
  exact ⟨i,hi,j,hj,k,hk,li,ei,lj,ej,lk,ek⟩

end Rotor.OddSharp
end
