import JointJet

/-! The scale and compact parameter are frozen when differentiating in
the physical coefficients. The factor in the strength derivative occurs
twice, from both the input and the output coordinates. -/
open scoped ContDiff
noncomputable section
namespace Rotor.Joint

def change (α p : ℝ) (x : Arg) : Arg :=
  (x.1*α^3/p,p,p*x.2.2.1/α,p*x.2.2.2/α^2)

def liftB (α p : ℝ) (B : Arg → ℝ) (x : Arg) := α^3/p * B (change α p x)

variable {α p : ℝ} {B : Arg → ℝ} {x : Arg}

theorem analytic_lift (ha : AnalyticAt ℝ B (change α p x)) :
    AnalyticAt ℝ (liftB α p B) x := by
  have hc : ContDiffAt ℝ ω (change α p) x := by unfold change; fun_prop
  exact analyticAt_const.mul (ha.comp (f := change α p) hc.analyticAt)

theorem lift_second (ha : AnalyticAt ℝ B (change α p x)) (u v : ℝ) :
    second (liftB α p B) x u v = α^3/p * second B (change α p x) (p*u/α) (p*v/α^2) := by
  have he : liftB α p B ∘ line x u v = fun r =>
      α^3/p * (B ∘ line (change α p x) (p*u/α) (p*v/α^2)) r := by
    funext r
    apply congrArg (α^3/p * ·)
    apply congrArg B
    ext <;> simp [line,change] <;> ring
  rw [second_eq (analytic_lift ha),second_eq ha,he,deriv_const_mul_field',deriv_const_mul_field]

theorem lift_strength (ha : AnalyticAt ℝ B (change α p x)) :
    deriv (fun ε => liftB α p B (ε,x.2)) x.1 =
      (α^3/p)^2 * deriv (fun η => B (η,(change α p x).2)) (change α p x).1 := by
  let f := fun η => B (η,(change α p x).2)
  have hd : DifferentiableAt ℝ f (change α p x).1 :=
    ha.differentiableAt.comp (f := fun η => (η,(change α p x).2)) _ (by fun_prop)
  have dx := ((hasDerivAt_id' x.1).mul_const (α^3)).div_const p
  refine ((hd.hasDerivAt.comp x.1 dx).const_mul (α^3/p)).deriv.trans ?_
  unfold f
  ring

theorem conversion (hα : 0 < α) (hp : 0 < p) (ha : AnalyticAt ℝ B (change α p x)) :
    AnalyticAt ℝ (liftB α p B) x ∧
    second (liftB α p B) x 1 0 = α*p*second B (change α p x) 1 0 ∧
    cross (liftB α p B) x = p*cross B (change α p x) ∧
    second (liftB α p B) x 0 1 = p/α*second B (change α p x) 0 1 ∧
    det (liftB α p B) x = p^2*det B (change α p x) ∧
    deriv (fun ε => liftB α p B (ε,x.2)) x.1 =
      (α^3/p)^2 * deriv (fun η => B (η,(change α p x).2)) (change α p x).1 := by
  have h (u v : ℝ) : second (liftB α p B) x u v =
      u^2*(α*p*second B (change α p x) 1 0) +
      2*u*v*(p*cross B (change α p x)) + v^2*(p/α*second B (change α p x) 0 1) := by
    rw [lift_second ha,quadratic B]
    field_simp
  have h₁ : second (liftB α p B) x 1 0 = α*p*second B (change α p x) 1 0 := by
    simpa using h 1 0
  have h₂ : second (liftB α p B) x 0 1 = p/α*second B (change α p x) 0 1 := by
    simpa using h 0 1
  have h₃ : cross (liftB α p B) x = p*cross B (change α p x) := by
    rw [cross,h 1 1,h₁,h₂]
    ring
  refine ⟨analytic_lift ha,h₁,h₃,h₂,?_,lift_strength ha⟩
  rw [det,det,h₁,h₂,h₃]
  field_simp

end Rotor.Joint
end
