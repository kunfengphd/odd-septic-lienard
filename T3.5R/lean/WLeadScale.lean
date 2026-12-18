import WLeadTail

/-! Positive homothety of a first-hit problem. Since both coordinates
are multiplied by the same positive constant, the clock and the
ordering of all earlier points of the orbit remain unchanged. -/
open Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit

variable {μ : Model} {n : ℕ} {d ρ a b c z : ℝ}
variable {l : VarFlow.Tail} {k : VarFlow.Knobs} {s y : ℝ}

theorem transfer_hit (hρ : 0 < ρ)
    (hf : ∀ x, force μ (√ρ*x) = √ρ * VarFlow.friction l k x)
    (h : VarFlow.PhysicalHit l (VarFlow.peak l (k,z/2)) s y) :
    AnalyticFlow.PhysicalHit μ.tail (AnalyticFlow.peak μ.tail (knobs μ,ρ*z/2)) s (√ρ*y) := by
  obtain ⟨f,h₀,hd,hx,hy,hn,hp⟩ := h
  have hr := Real.sqrt_pos.mpr hρ
  refine ⟨fun t => √ρ • f t,?_,?_,?_,?_,mul_ne_zero hr.ne' hn,?_⟩
  · change √ρ • f 0 = _
    rw [h₀]
    change √ρ • (√(2*(z/2)),VarFlow.friction l k (√(2*(z/2)))) =
      (√(2*(ρ*z/2)),force μ (√(2*(ρ*z/2))))
    rw [show 2 * (ρ*z/2) = ρ*(2*(z/2)) by ring,Real.sqrt_mul hρ.le,hf]
    rfl
  · intro t ht
    have ht' := (hd t ht).const_smul (√ρ)
    change HasDerivAt (fun t => √ρ • f t)
      (√ρ * (f t).2 - force μ (√ρ*(f t).1), -(√ρ*(f t).1)) t
    rw [hf,← mul_sub,← mul_neg]
    exact ht'
  · change √ρ * (f s).1 = 0
    rw [hx,mul_zero]
  · change √ρ * (f s).2 = √ρ * y
    rw [hy]
  · intro t ht
    exact mul_pos hr (hp t ht)

theorem transfer_energy (hρ : 0 < ρ)
    (hf : ∀ x, force μ (√ρ*x) = √ρ * VarFlow.friction l k x)
    (h : (k,z/2) ∈ VarFlow.domain l) :
    live μ (ρ*z/2) ∧ E μ (ρ*z/2) = ρ * VarFlow.energy l (k,z/2) := by
  obtain ⟨_,hz,s,r,u,v,hs,hr,h₁,h₂,_⟩ := h
  have hu := transfer_hit hρ hf h₁
  have hv := transfer_hit hρ hf h₂
  have ht : 0 < ρ*z/2 := by rw [mul_div_assoc]; exact mul_pos hρ hz
  refine ⟨⟨_,ht,s,r,√ρ*u,√ρ*v,hs,hr,hu,hv,rfl⟩,?_⟩
  change AnalyticFlow.energy μ.tail (knobs μ,ρ*z/2) = _
  rw [AnalyticFlow.energy_eq hu hv hs hr,VarFlow.energy_eq h₁ h₂ hs hr,
    mul_pow,mul_pow,Real.sq_sqrt hρ.le]
  ring

theorem scale_energy (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hρ : 0 < ρ) (h : scaledLive μ n d ρ a b c z) :
    live (physical μ n d ρ a b c) (ρ*z/2) ∧
    E (physical μ n d ρ a b c) (ρ*z/2) = ρ * scaledE μ n d ρ a b c z :=
  transfer_energy hρ (scale_force hn hd hl hρ) h

theorem scaledLive.near (h : scaledLive μ n d ρ a b c z) :
    ∀ᶠ u in 𝓝 z, scaledLive μ n d ρ a b c u :=
  (show ContinuousAt (fun u : ℝ => ((ρ,μ.ε*d*ρ^n,a,b,c),u/2)) z by fun_prop).eventually
    ((VarFlow.domain_open _).mem_nhds h)

theorem scaledLive.regular (h : scaledLive μ n d ρ a b c z) :
    AnalyticAt ℝ (scaledE μ n d ρ a b c) z :=
  (VarFlow.energy_analytic _ _ h).comp (f := fun u : ℝ => ((ρ,μ.ε*d*ρ^n,a,b,c),u/2))
    (show ContDiffAt ℝ ω (fun u : ℝ => ((ρ,μ.ε*d*ρ^n,a,b,c),u/2)) z by fun_prop).analyticAt

theorem scale_stationary (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hρ : 0 < ρ) (h : scaledLive μ n d ρ a b c z)
    (h0 : deriv (scaledE μ n d ρ a b c) z = 0) :
    deriv (E (physical μ n d ρ a b c)) (ρ*z/2) = 0 := by
  let m := physical μ n d ρ a b c
  have hh : live m (ρ*z/2) := (scale_energy hn hd hl hρ h).1
  have hy := h.regular.differentiableAt.hasDerivAt.const_mul ρ
  have hs : HasDerivAt (fun u => ρ*u/2) (ρ/2) z := by
    simpa using ((hasDerivAt_id' z).const_mul ρ).div_const 2
  have hx := hh.energy_analytic.differentiableAt.hasDerivAt.comp z hs
  have he : E m ∘ (fun u => ρ*u/2) =ᶠ[𝓝 z] fun u => ρ * scaledE μ n d ρ a b c u :=
    h.near.mono fun _ hu => (scale_energy hn hd hl hρ hu).2
  have eq := hx.unique (hy.congr_of_eventuallyEq he)
  rw [h0,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (half_pos hρ).ne'

end Rotor.WLead
end
