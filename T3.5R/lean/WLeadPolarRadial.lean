import WLeadPolarIntegral

/-! Verification of all three coefficients of the polar ODE after
clearing its angular denominator. The residual is an exact multiple
of the fourth power of the damping, for every angle. -/
open Real
noncomputable section
namespace Rotor.Drift.Polar

def approx (t η θ : ℝ) := 1 + η*(sin θ*cos θ*P t (cos θ^2)) +
    η^2*Q t (cos θ^2) + η^3*primitive t θ

def v₁ (t z : ℝ) := -(1-z)*damping t z
def v₂ (t z u : ℝ) := -u*(1-z)*(J t z*P t z + damping t z ^ 2)

theorem velocity (t η θ : ℝ) :
    deriv (approx t η) θ = η*v₁ t (cos θ^2) +
      η^2*v₂ t (cos θ^2) (sin θ*cos θ) + η^3*T t (cos θ^2) := by
  have hc := hasDerivAt_cos θ
  have hs := hasDerivAt_sin θ
  have hp := (hs.mul hc).mul ((deriv_P t _).comp θ (hc.pow 2))
  have hq := (deriv_Q t _).comp θ (hc.pow 2)
  have hv := (((hp.const_mul η).const_add 1).add
    (hq.const_mul (η^2))).add ((derivative t θ).const_mul (η^3))
  refine (show HasDerivAt (approx t η) _ θ from hv).deriv.trans ?_
  rw [v₁,v₂,← first]
  rw [second]
  norm_num
  linear_combination -η*(P t (cos θ^2) + 2*cos θ^2*p t (cos θ^2)) * Real.sin_sq_add_cos_sq θ

theorem damping_shift (t z x : ℝ) :
    damping t (z+x) = damping t z + x*D t z + x^2*d t z/2 + 7*x^3 := by
  unfold damping D d Seventh.a Seventh.b
  ring

theorem damping_expansion (t z X Y U : ℝ) :
    ∃ E : ℝ → ℝ, Continuous E ∧ ∀ η,
      damping t (z*(1+η*X+η^2*Y+η^3*U)^2) =
        damping t z + η*(2*z*X*D t z) +
        η^2*(z*(2*Y+X^2)*D t z+(2*z*X)^2*d t z/2) + η^3*E η := by
  let L := 2*z*X
  let M := z*(2*Y+X^2)
  let H := fun η : ℝ => z*(2*U+2*X*Y+η*(Y^2+2*X*U)+2*η^2*Y*U+η^3*U^2)
  let E := fun η : ℝ => H η*D t z + (M+η*H η)*(2*L+η*(M+η*H η))*d t z/2 +
    7*(L+η*M+η^2*H η)^3
  refine ⟨E,by unfold E H; fun_prop,?_⟩
  intro η
  have h : z*(1+η*X+η^2*Y+η^3*U)^2 = z+(η*L+η^2*M+η^3*H η) := by
    unfold L M H
    ring
  rw [h,damping_shift]
  change _ = damping t z + η*(L*D t z) + η^2*(M*D t z + L^2*d t z/2) + η^3*E η
  unfold E
  ring

set_option maxHeartbeats 1500000 in
theorem residual {u z : ℝ} (hu : u^2 = z*(1-z)) (t U : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ η,
      let r := 1+η*(u*P t z)+η^2*Q t z+η^3*U
      let v := η*v₁ t z+η^2*v₂ t z u+η^3*T t z
      v*(1-η*u*damping t (z*r^2)) + η*(1-z)*r*damping t (z*r^2) = η^4*R η := by
  obtain ⟨E,hE,he⟩ := damping_expansion t z (u*P t z) (Q t z) U
  let A := (1-z)*(u*P t z)-u*v₁ t z
  let B := (1-z)*Q t z-u*v₂ t z u
  let C := (1-z)*U-u*T t z
  let L := 2*z*(u*P t z)*D t z
  let M := z*(2*Q t z+(u*P t z)^2)*D t z+(2*z*(u*P t z))^2*d t z/2
  have h₁ : v₁ t z + (1-z)*damping t z = 0 := by unfold v₁; ring
  have h₂ : v₂ t z u + A*damping t z + (1-z)*L = 0 := by
    unfold A L v₁ v₂ J
    ring
  have h₃ : T t z + B*damping t z + A*L + (1-z)*M = 0 := by
    unfold A B L M v₁ v₂ T J
    rw [← hu]
    ring
  let R := fun η => (1-z)*E η + A*(M+η*E η) + B*(L+η*M+η^2*E η) +
      C*(damping t z+η*L+η^2*M+η^3*E η)
  refine ⟨R,by unfold R; fun_prop,?_⟩
  intro η
  dsimp only
  have hd : damping t (z*(1+η*(u*P t z)+η^2*Q t z+η^3*U)^2) =
      damping t z+η*L+η^2*M+η^3*E η := he η
  rw [hd]
  have hv : (1-z)*(1+η*(u*P t z)+η^2*Q t z+η^3*U) - u*(η*v₁ t z+η^2*v₂ t z u+η^3*T t z) =
      1-z+η*A+η^2*B+η^3*C := by
    unfold A B C
    ring
  unfold R
  linear_combination η*h₁ + η^2*h₂ + η^3*h₃ +
    η*(damping t z+η*L+η^2*M+η^3*E η)*hv

theorem radial (t θ : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ η,
      let r := approx t η θ
      let q := damping t (cos θ^2 * r^2)
      deriv (approx t η) θ * (1 - η*(sin θ*cos θ)*q) +
        η*(1-cos θ^2)*r*q = η^4*R η := by
  have hu : (sin θ*cos θ)^2 = cos θ^2*(1-cos θ^2) := by
    rw [mul_pow,Real.sin_sq,mul_comm]
  obtain ⟨R,hR,hr⟩ := residual hu t (primitive t θ)
  refine ⟨R,hR,?_⟩
  intro η
  rw [velocity]
  exact hr η

end Rotor.Drift.Polar
end
