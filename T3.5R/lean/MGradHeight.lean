import MGradWeight

/-! The two endpoint integrating factors coincide at a stationary
displacement. This gives one continuous weight even at the turning point. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit

variable {μ : Model} {t : ℝ}

theorem height_family (hp : live μ t) : Family μ t t 0 0 (Xp μ) (Yp μ) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ hs => (hp.smooth hs).1.of_le (by norm_num),
    fun _ hs => (hp.smooth hs).2.of_le (by norm_num),?_⟩
  intro s hs
  have hz : ContinuousAt (z0 μ) t := (AnalyticFlow.peak_smooth
    (p := (knobs μ,t)) μ.tail hp.hits.1).continuousAt.comp
      (show ContinuousAt (fun r => (knobs μ,r)) t from continuousAt_const.prodMk continuousAt_id)
  have ha : ContinuousAt (fun r => (s,z0 μ r)) t := continuousAt_const.prodMk hz
  filter_upwards [ha.eventually ((AnalyticFlow.isOpen_available μ.tail).mem_nhds (hp.path hs))]
    with r hr
  have hd := OddRotate.solves (μ := μ) (j := s) (t := r) hr
  rw [zero_mul,add_zero]
  exact ⟨hd.dx,hd.dy⟩

theorem durations (hp : live μ t) :
    DifferentiableAt ℝ (L μ) t ∧ DifferentiableAt ℝ (R μ) t := by
  have e := hp.excursion
  have hd : DifferentiableAt ℝ (fun u : ℝ => (knobs μ,u)) t :=
    by fun_prop
  have hl := (AnalyticFlow.endpoint_regular (p := (knobs μ,t)) hp.hits.1 e.contacts.1
    (show 0 < (-1:ℝ)*L μ t by simpa using e.left)).1.differentiableAt
  have hr := (AnalyticFlow.endpoint_regular (p := (knobs μ,t)) hp.hits.1 e.contacts.2
    (show 0 < (1:ℝ)*R μ t by simpa using e.right)).1.differentiableAt
  exact ⟨hl.comp t hd,hr.comp t hd⟩

theorem factor_end (hp : live μ t) (hstat : deriv (E μ) t = 0) :
    factor μ t (R μ t) = 1 := by
  let W := det μ t t (Xp μ) (Yp μ)
  have hv := height_family hp
  obtain ⟨hl,hr⟩ := durations hp
  have hd : HasDerivAt (E μ) (W (L μ t) - W (R μ t)) t :=
    hv.gap (l := L μ) (r := R μ) hp rfl rfl hl hr
  have he : W (L μ t) = W (R μ t) := sub_eq_zero.mp (hd.deriv.symm.trans hstat)
  have h₁ : 0 < W (L μ t) := by
    have h₂ : HasDerivAt (fun r => (α μ r)^2 / 2) (W (L μ t)) t :=
      hv.endpoint (τ := L μ) (left_mem_Icc.mpr (span hp).le) hp.excursion.start rfl hl
    have h₃ := (hp.α_analytic.differentiableAt.hasDerivAt.pow 2).div_const (2:ℝ)
    rw [h₂.unique h₃]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have hu := hp.α_pos
    have hd' := hp.α_deriv
    positivity
  have hint := integral_law hp (hv.law hp)
  change _ = W (L μ t) - W (R μ t) * factor μ t (R μ t) at hint
  simp only [zero_mul,intervalIntegral.integral_zero,← he] at hint
  exact mul_left_cancel₀ h₁.ne' (show W (L μ t)*factor μ t (R μ t) = W (L μ t)*1 by
    linarith only [hint])

theorem stationary_integral {n : ℕ} {W : ℝ → ℝ}
    (hp : live μ t) (hstat : deriv (E μ) t = 0)
    (hw : DetLaw μ t μ.ε n W) :
    W (L μ t) - W (R μ t) =
      ∫ s in L μ t..R μ t, weight μ t s * (Z μ t s)^n := by
  have he := integral_law hp hw
  rw [factor_end hp hstat,mul_one] at he
  exact he.symm

theorem c_integral (hp : live μ t) (hstat : deriv (E μ) t = 0) :
    deriv (OddRotate.gap μ t) μ.c = ∫ s in L μ t..R μ t, weight μ t s := by
  have hw : DetLaw μ t μ.ε 0 (OddRotate.W μ t) := by
    intro s hs
    rw [pow_zero,mul_one]
    exact OddRotate.determinant hp hs
  rw [(OddRotate.end_gap hp).deriv,stationary_integral hp hstat hw]
  simp only [pow_zero,mul_one]

end Rotor.MGrad
end
