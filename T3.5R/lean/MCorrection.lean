import MCorrectionRay

/-! From drift at the fixed peak to the second-order shift of an even fold.
The remainder is itself analytic in the perturbation parameter. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Correction
open DoubleChart

theorem shift {F : Args → ℝ} {B Z : ℝ → ℝ} {b z L : ℝ}
    (ha : ContDiffAt ℝ ω F ((0,b),z))
    (hs : deriv (fun v => F ((0,b),v)) z = 0)
    (hβ : deriv (fun v => F ((0,v),z)) b ≠ 0)
    (hb : B 0 = b) (hz : Z 0 = z) (hB : AnalyticAt ℝ B 0) (hZ : AnalyticAt ℝ Z 0)
    (he : ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η)
    (hf : ∀ᶠ η in 𝓝 (0:ℝ), F ((η,B η),Z η) = 0)
    (hl : Tendsto (fun η => F ((η,b),z)/η^2) (𝓝[≠] 0) (𝓝 L)) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B η = b + (-L / deriv (fun v => F ((0,v),z)) b) * η^2 + η^4 * R η := by
  obtain ⟨u,hu,eu,heu⟩ := even2 hB (he.mono fun _ h => h.1)
  obtain ⟨v,hv,ev,_⟩ := even2 hZ (he.mono fun _ h => h.2)
  obtain ⟨g,hg,eg,er⟩ := ray ha hs hu hv
  rw [hb] at eu
  rw [hz] at ev
  have hL : L = -g 0 := by
    apply tendsto_nhds_unique hl
    refine (hg.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds er,nhdsWithin_le_nhds eu,nhdsWithin_le_nhds ev,
      nhdsWithin_le_nhds hf,self_mem_nhdsWithin] with η hr hu' hv' hf' (hn : η ≠ 0)
    rw [← hu',← hv',hf',zero_sub] at hr
    apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
    linarith
  have h₂ : -L / deriv (fun v => F ((0,v),z)) b = u 0 := by
    rw [hL,neg_neg,eg]
    field_simp
  obtain ⟨R,hR,hr,_⟩ := even2 hu heu
  refine ⟨R,hR,?_⟩
  filter_upwards [eu,hr] with η hx hy
  rw [hx,hy,h₂]
  ring

end Rotor.Correction
end
