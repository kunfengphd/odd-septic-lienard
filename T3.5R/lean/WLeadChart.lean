import WLeadParity
import WLeadBoundary
import WLeadCubic
import WNormalize
import DoubleChart

open Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open VarFlow

def normalized (p : ℝ × Spec) := H septic p / (π*p.2.2.2.2.2/2)

theorem normal_zero (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    normalized (0,w,a,b,c,z) = cubic w a b c z := by
  have h (x : ℝ) : high septic w x = w*x^7 := by simp [high,septic]
  unfold normalized
  rw [H_zero,(energy_cubic septic w w h a b c hz).deriv]
  exact mul_div_cancel_right₀ _ (by dsimp; positivity)

theorem normal_smooth (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ ω normalized (0,w,a,b,c,z) := by
  have hh : ContDiffAt ℝ ω (H septic) (0,w,a,b,c,z) := (H_analytic septic w a b c hz).contDiffAt
  exact hh.div (by fun_prop) (by dsimp; positivity)

theorem normal_factor (η w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    energy septic ((w,η,a,b,c),z/2) = η * (π*z/2) * normalized (η,w,a,b,c,z) := by
  rw [H_factor _ _ _ _ _ _ hz,normalized,mul_assoc]
  exact congrArg (η * ·) (mul_div_cancel₀ _ (by positivity : π*z/2 ≠ 0)).symm

theorem normal_even {η w a b c z : ℝ} (hz : 0 < z)
    (hd : ((w,η,a,b,c),z/2) ∈ domain septic) :
    normalized (-η,w,a,b,c,z) = normalized (η,w,a,b,c,z) := by
  by_cases h : η = 0
  · simp [h]
  have E := (energy_odd hd).2
  rw [normal_factor _ _ _ _ _ hz,normal_factor _ _ _ _ _ hz,neg_mul,neg_mul,neg_inj] at E
  exact mul_left_cancel₀ (mul_ne_zero h (by positivity)) E

theorem normal_derivative (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (fun η => normalized (η,w,a,b,c,z)) 0 = 0 := by
  let f := fun η => normalized (η,w,a,b,c,z)
  have hf : ContDiffAt ℝ ω f 0 := (normal_smooth w a b c hz).comp
    (f := fun η => (η,w,a,b,c,z)) 0 (by fun_prop)
  have hm : (fun η => f (-η)) =ᶠ[𝓝 0] f := by
    have hp : ContinuousAt (fun η : ℝ => ((w,η,a,b,c),z/2)) 0 := by fun_prop
    filter_upwards [hp.eventually ((domain_open septic).mem_nhds
      (domain_zero septic w a b c hz))] with η h
    exact normal_even hz h
  have d := (hf.differentiableAt (by simp)).hasDerivAt
  have h' : HasDerivAt (fun η => f (-η)) (deriv f 0 * (-1)) 0 :=
    HasDerivAt.comp_of_eq 0 d (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have he := h'.unique (d.congr_of_eventuallyEq hm)
  change deriv f 0 = 0
  linarith

theorem normal_stationary {η w a b c z : ℝ} (hz : 0 < z)
    (hd : ((w,η,a,b,c),z/2) ∈ domain septic)
    (hf : DifferentiableAt ℝ (fun u => normalized (η,w,a,b,c,u)) z)
    (h : normalized (η,w,a,b,c,z) = 0)
    (h' : deriv (fun u => normalized (η,w,a,b,c,u)) z = 0) :
    Stationary w η a b c z := by
  refine ⟨hd,by rw [normal_factor _ _ _ _ _ hz,h,mul_zero],?_⟩
  have hs : (fun u => energy septic ((w,η,a,b,c),u/2)) =ᶠ[𝓝 z]
      fun u => η * (π*u/2) * normalized (η,w,a,b,c,u) :=
    (eventually_gt_nhds hz).mono fun _ hu => normal_factor _ _ _ _ _ hu
  have ha : DifferentiableAt ℝ (fun u : ℝ => η * (π*u/2)) z := by fun_prop
  have d := (ha.hasDerivAt.mul hf.hasDerivAt).congr_of_eventuallyEq hs
  rw [d.deriv]
  simp [h,h']

abbrev Law := ℝ × ℝ → Spec

def args (P : Law) (p : DoubleChart.Args) : ℝ × Spec :=
  let v := P p.1
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,p.2)

def surface (P : Law) (p : DoubleChart.Args) := normalized (args P p)

def FoldPoint (P : Law) (t b z : ℝ) :=
  let v := P (t,b)
  Stationary v.2.1 v.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 z

structure Center (P : Law) (G : ℝ → ℝ → ℝ) (b z : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω P (0,b)
  zero : ∀ v, (P (0,v)).1 = 0
  poly : ∀ v t, let r := P (0,v)
                cubic r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 t = G v t
  pos : 0 < z
  double : DoubleZero G b z

end Rotor.WLead
end
