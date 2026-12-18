import DriftLaw

open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.Drift

variable {F P Q S p q s : ℝ → ℝ} {C η u τ : ℝ}

def U (P Q S : ℝ → ℝ) (η x y : ℝ) :=
  x^2+y^2-1 + η*y*P x + η^2*Q x + η^3*y*S x

def M (p s : ℝ → ℝ) (η x : ℝ) := η*(p x + η^2*s x)
def N (F P Q S p s : ℝ → ℝ) (η x y : ℝ) :=
  -(y*F x*s x + p x*y*S x + s x*y*P x + η*s x*Q x + η^2*s x*y*S x)

theorem Law.identity (h : Law F C P Q S p q s) (η x y : ℝ) :
    2*x*(y-η*F x) + 2*y*(-x) +
    η*((-x)*P x + y*(p x*(y-η*F x))) +
    η^2*(q x*(y-η*F x)) +
    η^3*((-x)*S x + y*(s x*(y-η*F x))) =
    M p s η x * U P Q S η x y + η^3*(C+η*N F P Q S p s η x y) := by
  unfold M N U
  linear_combination η * h.first x + η^2*y * h.second x + η^3 * h.third x

theorem Law.rate (h : Law F C P Q S p q s) {X Y : ℝ → ℝ}
    (dx : HasDerivAt X ((Y u-η*F (X u))*τ) u)
    (dy : HasDerivAt Y (-X u*τ) u) :
    HasDerivAt (fun v => U P Q S η (X v) (Y v))
      ((M p s η (X u) * U P Q S η (X u) (Y u) +
        η^3*(C+η*N F P Q S p s η (X u) (Y u))) * τ) u := by
  have e := ((((dx.pow 2).add (dy.pow 2)).sub_const 1).add
    ((dy.const_mul η).mul ((h.dp _).comp u dx)))
  have r := (e.add (((h.dq _).comp u dx).const_mul (η^2))).add
    ((dy.const_mul (η^3)).mul ((h.ds _).comp u dx))
  rw [← h.identity]
  apply r.congr_deriv
  simp only [Function.comp_apply]
  ring

def residual (P Q S : ℝ → ℝ) (η L : ℝ) (X Y : ℝ → ℝ) (u : ℝ) :=
  U P Q S η (X u) (Y u) / η^3 - L*u

def err (F P Q S p s : ℝ → ℝ) (η C L τ u x y : ℝ) :=
  (M p s η x * (L*u) + C + η*N F P Q S p s η x y)*τ - L

theorem Law.residual_rate (h : Law F C P Q S p q s) (hη : η ≠ 0) (L : ℝ)
    {X Y : ℝ → ℝ} (dx : HasDerivAt X ((Y u-η*F (X u))*τ) u)
    (dy : HasDerivAt Y (-X u*τ) u) :
    HasDerivAt (residual P Q S η L X Y)
      ((M p s η (X u)*τ)*residual P Q S η L X Y u +
       err F P Q S p s η C L τ u (X u) (Y u)) u := by
  have he := ((h.rate dx dy).div_const (η^3)).sub ((hasDerivAt_id' u).const_mul L)
  apply he.congr_deriv
  unfold residual err
  field_simp
  ring

theorem Law.initial (h : Law F C P Q S p q s) (hη : η ≠ 0) :
    U P Q S η 1 (η*F 1) / η^3 = η*F 1*S 1 := by
  rw [div_eq_iff (pow_ne_zero _ hη)]
  unfold U
  linear_combination η^2 * h.peak

end Rotor.Drift
end
