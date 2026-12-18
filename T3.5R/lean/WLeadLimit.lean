import WLeadWork
import WLeadOrbit
import WLeadLam

/-! The first variation of the signed energy is computed before
specializing to a monic leading term. This also gives the weak
perturbation formula for other choices of the low coefficients. -/
open Set Filter Real intervalIntegral
open scoped Topology
noncomputable section
namespace Rotor.WLead
open VarFlow

variable {l : Tail} {σ w a b c z τ : ℝ}

theorem cost_zero (h : duration l σ (base w a b c z) = τ) :
    cost l σ (base w a b c z) =
      ∫ t in (0:ℝ)..τ, powerLoss l (w,0,a,b,c) (wave z t) := by
  have he (u : ℝ) : integrand l σ (base w a b c z) u =
      τ * powerLoss l (w,0,a,b,c) (wave z (u*τ)) := by
    rw [integrand,h,harmonic_state]
    rfl
  unfold cost
  simp only [he,integral_const_mul]
  simpa only [smul_eq_mul,zero_mul,one_mul] using
    smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t => powerLoss l (w,0,a,b,c) (wave z t)) τ

theorem work_zero (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    work l ((w,0,a,b,c),z/2) =
    ∫ t in -(π/2)..π/2, powerLoss l (w,0,a,b,c) (wave z t) := by
  have hc : Continuous (fun t => powerLoss l (w,0,a,b,c) (wave z t)) :=
    (loss_continuous l).comp (continuous_const.prodMk
      (show Continuous (wave z) by unfold wave; fun_prop))
  obtain ⟨hm,hp⟩ := times_zero l w a b c hz
  change cost l 1 (base w a b c z) - cost l (-1) (base w a b c z) = _
  rw [cost_zero hp,cost_zero hm,sub_eq_add_neg,← integral_symm,add_comm]
  exact integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem energy_derivative (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun η => energy l ((w,η,a,b,c),z/2))
      (∫ t in -(π/2)..π/2, powerLoss l (w,0,a,b,c) (wave z t)) 0 := by
  let p : ℝ → Data := fun η => ((w,η,a,b,c),z/2)
  have hp : ContinuousAt p 0 := by unfold p; fun_prop
  have hd : p 0 ∈ domain l := domain_zero l w a b c hz
  have hs : slope (fun η => energy l (p η)) 0 =ᶠ[𝓝[≠] (0:ℝ)] fun η => work l (p η) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hp.eventually ((domain_open l).mem_nhds hd))] with η hη h
    have he : η ≠ 0 := hη
    rw [slope_def_field,energy_work h,energy_work hd]
    change (η * _ - 0 * _) / (η-0) = _
    simp [he]
  rw [← work_zero l w a b c hz,hasDerivAt_iff_tendsto_slope]
  exact (((work_continuous hd).comp hp).tendsto.mono_left nhdsWithin_le_nhds).congr' hs.symm

theorem energy_lead (l : Tail) (n : ℕ) (hl : ∀ x, high l 0 x = x^(2*n+1))
    (β : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun η => energy l ((0,η,-1,β,0),z/2)) ((π*z/2) * lead n β z) 0 := by
  have e (x : ℝ) : powerLoss l (0,0,-1,β,0) x = x^2 * (x^(2*n) - x^4 + β*x^2) := by
    simp only [powerLoss,hl,pow_succ]
    ring
  have d := energy_derivative l 0 (-1) β 0 hz
  simp only [e] at d
  rw [← harmonic_lead n β hz,← mul_assoc (π*z/2)]
  have h : π*z/2 * (2/(π*z)) = 1 := by field_simp
  rw [h,one_mul]
  exact d

end Rotor.WLead
end
