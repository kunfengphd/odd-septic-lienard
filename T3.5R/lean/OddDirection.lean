import OddFoldCurve

/-! Orientation of a stationary zero for a nonnegative linear coefficient.
The two axis velocities coincide at the zero of the first derivative.
Their common positive value converts the slope of the logarithmic ratio
into the second derivative of the energy displacement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

variable {μ : Model} {t : ℝ}

theorem direction (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) : 0 < deriv (deriv (E μ)) t := by
  let X := OddAxis.X μ.tail (knobs μ)
  let Y := OddAxis.Y μ.tail (knobs μ)
  obtain ⟨hx,hy,_⟩ := OddAxis.regular hp
  have he : deriv (E μ) =ᶠ[𝓝 t] X - Y :=
    hp.near.mono (fun _ hs => (OddAxis.regular hs).2.2.deriv)
  have hxy : X t = Y t := sub_eq_zero.mp (he.eq_of_nhds.symm.trans hd)
  have hL : Septic.Flow.ratioLog X Y t = 0 := by
    rw [Septic.Flow.ratioLog,hxy,div_self hy.pos.ne',Real.log_one]
  have hR : 0 < deriv (Septic.Flow.ratioLog X Y) t := by
    rcases OddRoots.positive_intervals μ.positive
      (OddRoots.classify_nonneg h.1 h.2 μ.shape μ.a μ.b μ.c hc) with
      H|H|⟨a,b,H,h₁,h₂,h₃,h₄⟩
    · obtain ⟨_,x,hx',hx''⟩ := hp.loss_of_zero zero_lt_one (H.mono Icc_subset_Ici_self) hz
      exact (hx''.not_ge ((phi_zero μ).symm.trans_le (H self_mem_Ici hx'.1.le hx'.1).le)).elim
    · have hpre := H.prefix_negative (phi_zero μ)
      have hpos := (hp.candidate_of_prefix hpre hz.ge).prefix_deriv hpre
      exact (hpos.ne' hd).elim
    · have hk : k μ (b/2) = 0 := by
        change T35.Shape.k μ.ε (OddJet.P μ.tail μ.a μ.b μ.c) (b/2) = 0
        rw [T35.Shape.k,mul_div_cancel₀ _ two_ne_zero,H.hit',mul_zero,zero_div]
      have hab : a/2 < b/2 := by linarith [H.order]
      exact (hp.loss_of_zero (half_pos H.pos) h₁ hz).up
        (half_pos H.pos) hab h₁ h₂ h₃ hk h₄ hL
  have dx : Septic.Flow.Regular X t := hx
  have dy : Septic.Flow.Regular Y t := hy
  rw [(Septic.Flow.ratioLog_derivative dx.first dy.first dx.pos.ne' dy.pos.ne').deriv,
    Septic.Flow.slope,Septic.Flow.slope,hxy,← sub_div] at hR
  rw [he.deriv_eq,(dx.first.hasDerivAt.sub dy.first.hasDerivAt).deriv]
  exact (div_pos_iff_of_pos_right dy.pos).mp hR

/-- The analytic graph of the local zero set reaches a nondegenerate
maximum of the parameter c at every stationary zero in c ≥ 0. -/
theorem max_graph (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C t ∧ C t = μ.c ∧ deriv C t = 0 ∧
      deriv (deriv C) t < 0 ∧
      deriv (deriv (E μ)) t = -deriv (gap μ t) μ.c * deriv (deriv C) t ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (μ.c,t), live (vary μ p.1) p.2 ∧
        (E (vary μ p.1) p.2 = 0 ↔ C p.2 = p.1) := by
  obtain ⟨C,ha,he,h₁,_,h₂,hj⟩ := exists_quadratic_fold h hc hp hz hd
  refine ⟨C,ha,he,h₁,?_,h₂,hj⟩
  have H := direction h hc hp hz hd
  rw [h₂] at H
  by_contra! bad
  exact H.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (transverse hp).le) bad)

end Rotor.OddRotate
end
