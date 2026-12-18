import OddRightOrder

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

def vary (μ : Model) (c : ℝ) : Model := { μ with c := c }
def x (μ : Model) (t j c : ℝ) := Xp (vary μ c) j t
def y (μ : Model) (t j c : ℝ) := Yp (vary μ c) j t
def W (μ : Model) (t j : ℝ) :=
  (Yp μ j t - force μ (Xp μ j t)) * deriv (y μ t j) μ.c + Xp μ j t * deriv (x μ t j) μ.c
def gap (μ : Model) (t c : ℝ) := AnalyticFlow.energy μ.tail (knobs (vary μ c),t)
def data (μ : Model) (t c : ℝ) : AnalyticFlow.Data := (knobs (vary μ c),t)

theorem analytic_data (μ : Model) (t : ℝ) : AnalyticAt ℝ (data μ t) μ.c := by
  have h : ContDiffAt ℝ ω (fun c : ℝ => ((μ.ε,μ.a,μ.b,c),t)) μ.c := by fun_prop
  exact h.analyticAt

end Rotor.OddRotate
end
