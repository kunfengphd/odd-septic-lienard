import DivideAnalytic
import WLeadOrbit

/-! Analytic extension of the physical energy divided by damping,
jointly in damping, the tail parameter, all three low coefficients and height. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open VarFlow

abbrev Spec := ℝ × ℝ × ℝ × ℝ × ℝ

def chart (p : ℝ × Spec) : Data :=
  ((p.2.1,p.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1),p.2.2.2.2.2/2)

def raw (l : Tail) (p : ℝ × Spec) := energy l (chart p)
def H (l : Tail) := Divide.divide (raw l)

theorem H_analytic (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    AnalyticAt ℝ (H l) (0,w,a,b,c,z) := by
  have hc : ContDiffAt ℝ ω chart (0,w,a,b,c,z) := by unfold chart; fun_prop
  apply Divide.analytic (f := raw l)
    ((energy_analytic l _ (domain_zero l w a b c hz)).comp (f := chart) hc.analyticAt)
  have ht : ContinuousAt (fun p : Spec => p.2.2.2.2) (w,a,b,c,z) := by fun_prop
  filter_upwards [ht.eventually (eventually_gt_nhds hz)] with p hp
  exact energy_zero l p.1 p.2.1 p.2.2.1 p.2.2.2.1 hp

theorem H_zero (l : Tail) (w a b c z : ℝ) :
    H l (0,w,a,b,c,z) = deriv (fun η => energy l ((w,η,a,b,c),z/2)) 0 := by
  simp only [H,Divide.divide,ite_true,raw,chart]

theorem H_factor (l : Tail) (η w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    energy l ((w,η,a,b,c),z/2) = η * H l (η,w,a,b,c,z) := by
  by_cases he : η = 0
  · rw [he,zero_mul,energy_zero _ _ _ _ _ hz]
  simp only [H,Divide.divide,ite_eq_right he,raw,chart]
  field_simp

end Rotor.WLead
end
