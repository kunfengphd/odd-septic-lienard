import WLeadScale
import DTheorem

/-! Physical identification of the three boundary charts. -/
open Set Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit OddSharp

def septic : VarFlow.Tail := [(3,1,1)]
def Stationary (w η a b c z : ℝ) : Prop :=
  ((w,η,a,b,c),z/2) ∈ VarFlow.domain septic ∧
  VarFlow.energy septic ((w,η,a,b,c),z/2) = 0 ∧
  deriv (fun u => VarFlow.energy septic ((w,η,a,b,c),u/2)) z = 0

variable {μ : Model} {ρ a b c z w η A B C ε : ℝ}

theorem septic_force (hμ : μ.tail = [(3,1)]) (hρ : 0 < ρ)
    (h₇ : μ.ε*ρ^3 = η*w) (h₅ : μ.ε*A*ρ^2 = η*a)
    (h₃ : μ.ε*B*ρ = η*b) (h₁ : μ.ε*C = η*c) (x : ℝ) :
    force (adjust μ A B C) (√ρ*x) =
      √ρ * VarFlow.friction septic (w,η,a,b,c) x := by
  have h7 : (√ρ*x)^7 = √ρ * ρ^3 * x^7 := by
    rw [mul_pow,show (√ρ)^7 = √ρ * ((√ρ)^2)^3 by ring,Real.sq_sqrt hρ.le]
  have h5 : (√ρ*x)^5 = √ρ * ρ^2 * x^5 := by
    rw [mul_pow,show (√ρ)^5 = √ρ * ((√ρ)^2)^2 by ring,Real.sq_sqrt hρ.le]
  have h3 : (√ρ*x)^3 = √ρ * ρ * x^3 := by
    rw [mul_pow,show (√ρ)^3 = √ρ * (√ρ)^2 by ring,Real.sq_sqrt hρ.le]
  simp only [force,knobs,adjust,hμ,AnalyticFlow.friction,AnalyticFlow.high,VarFlow.friction,
    septic,VarFlow.high,show 2*3+1=7 by decide,h7,h5,h3,pow_one]
  linear_combination √ρ*x^7 * h₇ + √ρ*x^5 * h₅ + √ρ*x^3 * h₃ + √ρ*x * h₁

theorem Stationary.physical (h : Stationary w η a b c z) (hμ : μ.tail = [(3,1)])
    (hρ : 0 < ρ) (h₇ : μ.ε*ρ^3 = η*w) (h₅ : μ.ε*A*ρ^2 = η*a)
    (h₃ : μ.ε*B*ρ = η*b) (h₁ : μ.ε*C = η*c) :
    DGlobal.critical (adjust μ A B C) (ρ*z/2) := by
  let m := adjust μ A B C
  let p := fun u : ℝ => ((w,η,a,b,c),u/2)
  have hc : ContDiffAt ℝ ω p z := by unfold p; fun_prop
  have hd : p z ∈ VarFlow.domain septic := h.1
  have hf := septic_force hμ hρ h₇ h₅ h₃ h₁
  obtain ⟨ha,he⟩ := transfer_energy hρ hf hd
  refine ⟨ha,he.trans (by rw [h.2.1,mul_zero]),?_⟩
  have hh : AnalyticAt ℝ (VarFlow.energy septic ∘ p) z :=
    (VarFlow.energy_analytic septic _ hd).comp (f := p) hc.analyticAt
  have hy := hh.differentiableAt.hasDerivAt.const_mul ρ
  have hs : HasDerivAt (fun u => ρ*u/2) (ρ/2) z := by
    simpa using ((hasDerivAt_id' z).const_mul ρ).div_const 2
  have hx := ha.energy_analytic.differentiableAt.hasDerivAt.comp z hs
  have he' : E m ∘ (fun u => ρ*u/2) =ᶠ[𝓝 z] fun u => ρ * (VarFlow.energy septic ∘ p) u :=
    (hc.continuousAt.eventually ((VarFlow.domain_open septic).mem_nhds hd)).mono
      fun _ hu => (transfer_energy hρ hf hu).2
  have eq := hx.unique (hy.congr_of_eventuallyEq he')
  have h₀ : deriv (VarFlow.energy septic ∘ p) z = 0 := h.2.2
  rw [h₀,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (half_pos hρ).ne'

theorem septic_coeff (hμ : μ.tail = [(3,1)]) (A B C : ℝ) :
    DGlobal.coeff (adjust μ A B C) := ⟨3,1,[],hμ,le_rfl,one_ne_zero,by simp⟩

theorem boundary_one (hμ : μ.tail = [(3,1)]) (hA : 0 < A) (hb : 0 < b)
    (h : Stationary 1 (μ.ε*A^3) (-1) b 0 z) :
    DGlobal.Frontier (adjust μ (-A) 0 0) (A^2*b) := by
  have hc : DGlobal.critical (adjust μ (-A) (A^2*b) 0) (A*z/2) :=
    h.physical hμ hA (by ring) (by ring) (by ring) (by ring)
  obtain ⟨B,H,_⟩ := (septic_coeff hμ (-A) 0 0).exists_frontier
  have hf : DGlobal.Fold (DGlobal.base (adjust μ (-A) 0 0)) (A^2*b) :=
    ⟨by positivity,_,hc⟩
  rw [(H.negative (neg_lt_zero.mpr hA)).2.2.unique _ hf]
  exact H

theorem boundary_two (hμ : μ.tail = [(3,1)]) {s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h : Stationary 1 (μ.ε*(√s)^3) 0 (-1) c z) :
    DGlobal.Diagram (OddRotate.vary (adjust μ 0 (-s) 0)) ((√s)^3*c) := by
  have hh : DGlobal.critical (adjust μ 0 (-s) ((√s)^3*c)) (√s*z/2) :=
    h.physical hμ (sqrt_pos.mpr hs) (by ring) (by ring)
      (by rw [pow_succ,Real.sq_sqrt hs.le]; ring) (by ring)
  exact (septic_coeff hμ 0 (-s) 0).cSweep.diagram ⟨by positivity,_,hh⟩

theorem boundary_three (hμ : μ.tail = [(3,1)]) {s : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hc : 0 < c) (h : Stationary (s/a^2) (μ.ε*s^2/a) 1 (-1) c z) :
    DGlobal.Diagram (OddRotate.vary (adjust μ a (-s) 0)) (s^2*c/a) := by
  have hh : DGlobal.critical (adjust μ a (-s) (s^2*c/a)) (s/a*z/2) :=
    h.physical hμ (div_pos hs ha) (by field_simp) (by field_simp)
      (by field_simp) (by field_simp)
  exact (septic_coeff hμ a (-s) 0).cSweep.diagram ⟨by positivity,_,hh⟩

end Rotor.WLead
end
