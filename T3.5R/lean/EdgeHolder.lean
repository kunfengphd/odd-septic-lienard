import EdgeDerivative

/-! The Hölder estimate uses two independent points on either side of
the origin. The expansion follows from the analytic slope in the root
coordinate. -/
open Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace Rotor.Edge

variable {k : ℕ} {a b d ρ : ℝ} {f B : ℝ → ℝ}

def LocalHolder (h : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ U ∈ 𝓝 (0:ℝ), ∀ a ∈ U, ∀ b ∈ U, |h a-h b| ≤ C*|a-b|^γ

theorem power_gap (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b|^k ≤ |a^k-b^k| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have he := pow_add_pow_le (sub_nonneg.mpr h) hb hk.ne'
    rw [sub_add_cancel] at he
    exact (le_sub_iff_add_le.mpr he).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  have he := pow_add_pow_le (sub_nonneg.mpr h) ha hk.ne'
  rw [sub_add_cancel] at he
  exact (le_sub_iff_add_le.mpr he).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

theorem coordinate_holder (hk : 0 < k) (hd : 0 < d) (a b : ℝ) :
    |coordinate k d a-coordinate k d b| ≤
      (1/d)^((k:ℝ)⁻¹) * |a-b|^((k:ℝ)⁻¹) := by
  have hg := power_gap hk
    (show 0 ≤ coordinate k d a from Real.rpow_nonneg (le_max_right _ _) _)
    (show 0 ≤ coordinate k d b from Real.rpow_nonneg (le_max_right _ _) _)
  have step : |coordinate k d a-coordinate k d b|^k ≤ 1/d*|a-b| := by
    apply hg.trans
    unfold coordinate
    rw [Real.rpow_inv_natCast_pow (le_max_right _ _) hk.ne',
      Real.rpow_inv_natCast_pow (le_max_right _ _) hk.ne']
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [← sub_div,neg_sub_neg,abs_div,abs_of_pos hd,abs_sub_comm b a]
    exact le_of_eq (by ring)
  have hv := Real.rpow_le_rpow (by positivity) step
    (show 0 ≤ (k:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (abs_nonneg _) hk.ne',
    Real.mul_rpow (by positivity) (abs_nonneg _)] at hv
  exact hv

theorem Data.holder (h : Data k d f B) : LocalHolder (deriv B) ((k:ℝ)⁻¹) := by
  have hh : ContDiffAt ℝ 1 (response k f) 0 :=
    h.response_analytic.contDiffAt
  obtain ⟨K,S,hS,hl⟩ := hh.exists_lipschitzOnWith
  let U := {a | deriv B a = response k f (coordinate k d a)} ∩ coordinate k d ⁻¹' S
  have hu : U ∈ 𝓝 (0:ℝ) := inter_mem h.response_near
    ((coordinate_limit h.order h.scale) hS)
  have hd := h.scale
  refine ⟨(K:ℝ)*(1/d)^((k:ℝ)⁻¹),by positivity,U,hu,?_⟩
  intro a ha b hb
  rw [ha.1,hb.1,mul_assoc]
  have h₁ := hl.dist_le_mul _ ha.2 _ hb.2
  rw [Real.dist_eq,Real.dist_eq] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (coordinate_holder h.order hd a b) (by positivity))

theorem analytic_estimate (ha : AnalyticAt ℝ f 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0:ℝ), |f z - f 0| ≤ C*|z| := by
  obtain ⟨K,S,hS,hl⟩ := (show ContDiffAt ℝ 1 f 0 from
    ha.contDiffAt).exists_lipschitzOnWith
  refine ⟨K,?_⟩
  filter_upwards [hS] with z hz
  simpa only [Real.dist_eq,sub_zero] using hl.dist_le_mul z hz 0 (mem_of_mem_nhds hS)

theorem Data.expansion (h : Data k d f B) :
    (fun ρ => deriv B (-(d*ρ^k)) + ((k:ℝ)+1)/(k:ℝ)*f 0*ρ)
      =O[𝓝[>] (0:ℝ)] (fun ρ => ρ^2) := by
  obtain ⟨C,hC⟩ := analytic_estimate h.slope_analytic
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [h.response_left,nhdsWithin_le_nhds hC] with ρ he hc
  rw [he,show ρ * slope k f ρ + ((k:ℝ)+1)/(k:ℝ)*f 0*ρ =
    ρ*(slope k f ρ - slope k f 0) by simp only [slope]; ring,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_pow]
  linarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg ρ)]

theorem Data.value_expansion (h : Data k d f B) :
    (fun ρ => B (-(d*ρ^k)) - d*ρ^(k+1)*f 0)
      =O[𝓝[>] (0:ℝ)] (fun ρ => ρ^(k+2)) := by
  obtain ⟨C,hC⟩ := analytic_estimate h.analytic
  apply isBigO_iff.mpr
  refine ⟨d*C,?_⟩
  filter_upwards [h.left,nhdsWithin_le_nhds hC] with ρ he hc
  rw [he,← mul_sub,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos h.scale,abs_pow,abs_pow,pow_succ _ (k+1)]
  have hd := h.scale
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ d*|ρ|^(k+1) by positivity)]

end Rotor.Edge
end
