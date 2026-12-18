import WLeadJoint

/-! Differentiation of the joint expansion with respect to damping.
The remainder remains analytic at zero damping, including at the
quintic endpoint of the compact family. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint

def strength (f : Arg → ℝ) (y : Arg) := deriv (fun η => f (η,y.2)) y.1
def strengthR (R : Arg → ℝ) (y : Arg) := 4*R y + y.1*strength R y

variable {B Z : Arg → ℝ} {A : Coeff → ℝ} {R : Arg → ℝ} {p : ℝ}
variable {x : Coeff} {b z : ℝ}

theorem Germ.strength_smooth (h : Germ x b z B Z A R) :
    AnalyticAt ℝ (strengthR R) (0,x) := by
  let g := fun w : Coeff × ℝ => R (w.2,w.1)
  have hg : ContDiffAt ℝ ω g (x,0) := h.remainder.contDiffAt.comp
    (f := fun w : Coeff × ℝ => (w.2,w.1)) _ (by fun_prop)
  have hd : ContDiffAt ℝ ω (strength R) (0,x) :=
    (DoubleChart.slope_smooth hg).comp (f := fun w : Arg => (w.2,w.1)) (0,x)
      (show ContDiffAt ℝ ω (fun w : Arg => (w.2,w.1)) ((0,x) : Arg) by fun_prop)
  exact (analyticAt_const.mul h.remainder).add (analyticAt_fst.mul hd.analyticAt)

theorem Germ.strength_exact (h : Germ x b z B Z A R) :
    ∀ᶠ y in 𝓝 ((0,x) : Arg), deriv (fun η => B (η,y.2)) y.1 =
      2*y.1*A y.2 + y.1^3*strengthR R y := by
  filter_upwards [h.expansion.eventually_nhds,h.remainder.eventually_analyticAt]
    with y he hr
  let f := fun η : ℝ => (η,y.2)
  have hf : ContDiffAt ℝ ω f y.1 := by unfold f; fun_prop
  have hd : AnalyticAt ℝ (R ∘ f) y.1 :=
    hr.comp (f := f) (x := y.1) hf.analyticAt
  have hh : (fun η => B (η,y.2)) =ᶠ[𝓝 y.1]
      (fun η => B (0,y.2)+η^2*A y.2+η^4*(R ∘ f) η) :=
    hf.continuousAt.eventually he
  have ht := hasDerivAt_id' y.1
  have H := ((((ht.pow 2).mul_const (A y.2)).const_add (B (0,y.2))).add
    ((ht.pow 4).mul hd.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hh
  rw [H.deriv]
  simp only [strengthR,strength,Function.comp_def,f,Pi.pow_apply]
  push_cast
  ring

theorem Germ.strength_bound (h : Germ x b z B Z A R) :
    ∃ M > 0, ∀ᶠ y in 𝓝 ((0,x) : Arg),
    |deriv (fun η => B (η,y.2)) y.1 - 2*y.1*A y.2| ≤ M * |y.1|^3 := by
  let M := |strengthR R (0,x)| + 1
  have hp : |strengthR R (0,x)| < M := lt_add_one _
  refine ⟨M,(abs_nonneg _).trans_lt hp,?_⟩
  filter_upwards [h.strength_exact,h.strength_smooth.continuousAt.abs.eventually
    (eventually_lt_nhds hp)] with y he hy
  rw [he,add_sub_cancel_left,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hy.le (by positivity)

theorem Germ.decreasing (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R)
    (hp : p ∈ Icc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 ((0,origin p) : Arg), 0 < y.1 → deriv (fun η => B (η,y.2)) y.1 < 0 := by
  have ha : A (origin p) < 0 :=
    h.centered.self_of_nhds.trans_lt ((Drift.Compact.negative hp).trans_lt (by norm_num))
  let D := fun y : Arg => 2*A y.2 + y.1^2 * strengthR R y
  have hd : ContinuousAt D (0,origin p) :=
    (continuousAt_const.mul (h.leading.continuousAt.comp (x := (0,origin p))
      (f := Prod.snd) continuousAt_snd)).add
        ((continuousAt_fst.pow 2).mul h.strength_smooth.continuousAt)
  have hz : D (0,origin p) < 0 := by simp [D]; linarith
  filter_upwards [h.strength_exact,hd.eventually (eventually_lt_nhds hz)] with y he hy
  intro hη
  rw [he,show 2*y.1*A y.2 + y.1^3*strengthR R y = y.1*D y by unfold D; ring]
  exact mul_neg_of_pos_of_neg hη hy

end Rotor.Joint
end
