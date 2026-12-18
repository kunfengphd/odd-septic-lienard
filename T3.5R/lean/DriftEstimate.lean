import DriftLaw
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Drift

theorem small_error {g a b : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hi : |g 0| < δ/4)
    (h : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt g (a u*g u+b u) u)
    (ha : ∀ u ∈ Icc (0:ℝ) 1, |a u| < 1/2)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |b u| < δ/4) : |g 1| < δ := by
  have hc : ContinuousOn g (Icc (0:ℝ) 1) :=
    fun u hu => (h u hu).continuousAt.continuousWithinAt
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.abs
  have ht (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |g u| ≤ |g p| := hm hu
  apply (ht 1 (right_mem_Icc.mpr zero_le_one)).trans_lt
  rcases hp.1.eq_or_lt with e|e
  · rw [← e]; linarith
  have mem : ∀ s ∈ Ioo (0:ℝ) p, s ∈ Icc (0:ℝ) 1 :=
    fun _ hs => ⟨hs.1.le,hs.2.le.trans hp.2⟩
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope g (fun u => a u*g u+b u) e
    (hc.mono (Icc_subset_Icc_right hp.2)) (fun u hu => h u (mem u hu))
  rw [sub_zero,eq_div_iff e.ne'] at he
  have h₁ : |g p| ≤ |g 0| + |a s*g s + b s| := by
    calc
      _ = |g 0 + (a s*g s+b s)*p| := by rw [he]; ring_nf
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_pos e]
        exact add_le_add (le_refl _) (mul_le_of_le_one_right (abs_nonneg _) hp.2)
  have h₂ := abs_add_le (a s*g s) (b s)
  rw [abs_mul] at h₂
  have h₃ := mul_le_mul (ha _ (mem s hs)).le (ht s (mem s hs)) (abs_nonneg _) (by norm_num)
  linarith only [hi,h₁,h₂,h₃,hb s (mem s hs)]

theorem convergence {g a b : ℝ → ℝ → ℝ}
    (hi : Tendsto (fun η => g η 0) (𝓝[≠] 0) (𝓝 0))
    (h : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      HasDerivAt (g η) (a η u*g η u + b η u) u)
    (ha : ∀ u ∈ Icc (0:ℝ) 1, Tendsto (Function.uncurry a) (𝓝 (0,u)) (𝓝 0))
    (hb : ∀ u ∈ Icc (0:ℝ) 1, Tendsto (Function.uncurry b) (𝓝 (0,u)) (𝓝 0)) :
    Tendsto (fun η => g η 1) (𝓝[≠] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have ht {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝 (0:ℝ), |x| < r :=
    (continuousAt_id.abs).eventually (eventually_lt_nhds (by simpa using hr))
  have qa : ∀ᶠ η in 𝓝 (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, |a η u| < 1/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    exact (ha u hu).eventually (ht (by norm_num))
  have qb : ∀ᶠ η in 𝓝 (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, |b η u| < δ/4 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    exact (hb u hu).eventually (ht (by positivity))
  filter_upwards [hi.eventually (ht (show 0 < δ/4 by positivity)),h,
    nhdsWithin_le_nhds qa,nhdsWithin_le_nhds qb] with η h₁ h₂ h₃ h₄
  rw [Real.dist_eq,sub_zero]
  exact small_error hd h₁ h₂ h₃ h₄

end Rotor.Drift
end
