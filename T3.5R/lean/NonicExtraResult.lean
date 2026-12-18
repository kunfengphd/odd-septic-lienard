import NonicExtraChart

/-! Physical identification of the degree-nine critical ray.
A is the magnitude of the negative quintic coefficient, ε the given strength.
The sole smallness condition of the uniform estimate is on ε (80 A/189)². -/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Ninth
open DGlobal OddOrbit WLead
variable {A ε v z : ℝ}

def radius (A : ℝ) := √(80*A/189)
def intensity (ε A : ℝ) := ε*(radius A)^4

theorem radius_pos (hA : 0 < A) : 0 < radius A := by
  unfold radius
  positivity

theorem radius_sq (hA : 0 < A) : radius A ^ 2 = 80*A/189 := by
  exact Real.sq_sqrt (by positivity)

theorem slice_exact (hA : 0 < A) :
    slice constant A = radius A ^ 3 * Chart.b := by
  have e : radius A = √(80/189) * √A := by
    unfold radius
    rw [show 80*A/189 = (80/189)*A by ring,Real.sqrt_mul (by norm_num)]
  unfold slice constant Chart.b
  rw [cubed hA.le,e,mul_pow,pow_succ (√(80/189:ℝ)) 2,Real.sq_sqrt (by norm_num)]
  ring

theorem intensity_limit (he : 0 < ε) :
    Tendsto (intensity ε) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (intensity ε) 0 := by unfold intensity radius; fun_prop
    simpa only [intensity,radius,mul_zero,zero_div,Real.sqrt_zero,zero_pow (by decide : 4 ≠ 0)]
      using hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
  exact mul_pos he (pow_pos (radius_pos hA) _)

theorem scale_force (he : 0 < ε) (hA : 0 < A) (v x : ℝ) :
    force (system he (-A) (radius A ^ 3 * v) 0) (√(radius A)*x) =
    √(radius A) * VarFlow.friction Chart.l (1,intensity ε A,Chart.a,v,0) x := by
  have hr := radius_pos hA
  have h9 : (√(radius A)*x)^9 = √(radius A) * radius A ^ 4 * x^9 := by
    rw [mul_pow,show (√(radius A))^9 = √(radius A) * ((√(radius A))^2)^4 by ring,
      Real.sq_sqrt hr.le]
  have h5 : (√(radius A)*x)^5 = √(radius A) * radius A ^ 2 * x^5 := by
    rw [mul_pow,show (√(radius A))^5 = √(radius A) * ((√(radius A))^2)^2 by ring,
      Real.sq_sqrt hr.le]
  have h3 : (√(radius A)*x)^3 = √(radius A) * radius A * x^3 := by
    rw [mul_pow,show (√(radius A))^3 = √(radius A) * (√(radius A))^2 by ring,
      Real.sq_sqrt hr.le]
  rw [polynomial,h9,h5,h3]
  simp only [VarFlow.friction,Chart.l,VarFlow.high,intensity,Chart.a]
  have h : A = (189/80)*radius A^2 := by rw [radius_sq hA]; ring
  linear_combination -ε * √(radius A) * radius A^2 * x^5 * h

theorem real_critical (he : 0 < ε) (hA : 0 < A)
    (h : Chart.Stationary (intensity ε A) v z) :
    critical (system he (-A) (radius A ^ 3 * v) 0) (radius A*z/2) := by
  let m := system he (-A) (radius A ^ 3 * v) 0
  let p := Chart.point (intensity ε A) v
  have hr := radius_pos hA
  have hc : ContDiffAt ℝ ω p z := by unfold p Chart.point; fun_prop
  have hd : p z ∈ VarFlow.domain Chart.l := h.1
  have hf := scale_force he hA v
  obtain ⟨ha,he'⟩ := transfer_energy hr hf (z := z) hd
  refine ⟨ha,he'.trans (by exact congrArg (radius A * ·) h.2.1 |>.trans (mul_zero _)),?_⟩
  have hh : AnalyticAt ℝ (VarFlow.energy Chart.l ∘ p) z :=
    (VarFlow.energy_analytic Chart.l _ hd).comp (f := p) hc.analyticAt
  have hy := hh.differentiableAt.hasDerivAt.const_mul (radius A)
  have hs : HasDerivAt (fun u => radius A*u/2) (radius A/2) z := by
    simpa using ((hasDerivAt_id' z).const_mul (radius A)).div_const 2
  have hx := ha.energy_analytic.differentiableAt.hasDerivAt.comp z hs
  have hG : E m ∘ (fun u => radius A*u/2) =ᶠ[𝓝 z]
      fun u => radius A * (VarFlow.energy Chart.l ∘ p) u :=
    (hc.continuousAt.eventually ((VarFlow.domain_open Chart.l).mem_nhds hd)).mono
      fun u hu => (transfer_energy hr hf (z := u) hu).2
  have eq := hx.unique (hy.congr_of_eventuallyEq hG)
  have h₀ : deriv (VarFlow.energy Chart.l ∘ p) z = 0 := h.2.2
  rw [h₀,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (half_pos hr).ne'

/-- The analytic remainder is independent of the physical parameters.
The normalized intensity is positive and sufficiently small. -/
theorem uniform_correction :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ ε : ℝ, ∀ he : 0 < ε, ∀ A > 0, intensity ε A = η →
        threshold he (-A) / radius A ^ 3 =
          21/16 - (1230957/1677721600)*η^2 + η^4*R η ∧
        threshold he (-A) < slice constant A ∧ Inactive he A constant := by
  obtain ⟨B,Z,R,hR,hb⟩ := Chart.branch
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with η h
  intro ε he A hA hi
  have hstat : Chart.Stationary (intensity ε A) (B η) (Z η) := by rw [hi]; exact h.2.2.2
  have hc := real_critical he hA hstat
  have hr := pow_pos (radius_pos hA) 3
  have hm : threshold he (-A) = radius A ^ 3 * B η :=
    identify (coefficients he 0 0 0) (neg_lt_zero.mpr hA) (mul_pos hr h.1) hc
  have hlt : threshold he (-A) < slice constant A := by
    rw [hm,slice_exact hA]
    exact mul_lt_mul_of_pos_left h.2.1 hr
  refine ⟨?_,hlt,(threshold_spec he (-A)).inactive _ hlt.le⟩
  rw [hm,mul_div_cancel_left₀ _ hr.ne',h.2.2.1]
  unfold Chart.b Chart.k
  ring

/-- Corollary 7.3 at every fixed damping strength, including γ = κ₄. -/
theorem critical_ray (he : 0 < ε) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ A in 𝓝[>] (0:ℝ),
      threshold he (-A) / radius A ^ 3 =
        21/16 - (1230957/1677721600)*(intensity ε A)^2 + (intensity ε A)^4*R (intensity ε A) ∧
      threshold he (-A) < slice constant A ∧
      ∀ c > 0, {Γ | Orbit (system he (-A) (slice constant A) c) Γ} = ∅ := by
  obtain ⟨R,hR,hu⟩ := uniform_correction
  refine ⟨R,hR,?_⟩
  filter_upwards [(intensity_limit he).eventually hu,self_mem_nhdsWithin] with A h (hA : 0 < A)
  exact h ε he A hA rfl

/-- The two open ray cases and the formerly undecided equality case. -/
theorem classified_rays (he : 0 < ε) :
    (∀ γ < constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Active he A γ) ∧
    (∀ γ ≥ constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Inactive he A γ) := by
  refine ⟨(classification he).below,?_⟩
  intro γ hγ
  rcases hγ.eq_or_lt with rfl|h
  · obtain ⟨_,_,hr⟩ := critical_ray he
    exact hr.mono fun _ h => h.2.2
  exact (classification he).above γ h

end Rotor.Ninth
end
