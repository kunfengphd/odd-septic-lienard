import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The analytic traces used in the access theorem. The functions here are
restrictions to an arbitrary straight line through the interface. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Septic.Access

/-- Data for a twice differentiable trace, with no second order expansion assumed. -/
structure Trace where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  accel : ℝ
  d : ∀ t, HasDerivAt val (slope t) t
  dd : HasDerivAt slope accel 0

def inside (f b q : Trace) (t : ℝ) := f.val t + b.val t * (q.val t * q.val t)

theorem trace_first (f b q : Trace) (t : ℝ) :
    HasDerivAt (inside f b q)
      (f.slope t + (b.slope t * (q.val t * q.val t) +
          b.val t * (q.slope t * q.val t + q.val t * q.slope t))) t := by
  exact (f.d t).add ((b.d t).mul ((q.d t).mul (q.d t)))

theorem first_match (f b q : Trace) (h : q.val 0 = 0) :
    deriv (inside f b q) 0 = f.slope 0 := by
  rw [(trace_first f b q 0).deriv, h]
  ring

theorem jump_line (f b q : Trace) (h : q.val 0 = 0) :
    HasDerivAt (deriv (inside f b q)) (f.accel + 2 * b.val 0 * q.slope 0 ^ 2) 0 := by
  have he : deriv (inside f b q) = fun t =>
      f.slope t + (b.slope t * (q.val t * q.val t) +
          b.val t * (q.slope t * q.val t + q.val t * q.slope t)) :=
    funext (fun t => (trace_first f b q t).deriv)
  rw [he]
  have h2 := f.dd.add ((b.dd.mul ((q.d 0).mul (q.d 0))).add
    ((b.d 0).mul ((q.dd.mul (q.d 0)).add ((q.d 0).mul q.dd))))
  convert h2 using 1 <;> first | rfl | skip
  simp only [Pi.mul_apply, Pi.add_apply, h]
  ring

/-- The root c=g(r) obeys G_r+G_c g'=0 along its graph. -/
theorem root_second (a b s : ℝ → ℝ) (ar br ss : ℝ)
    (ha : HasDerivAt a ar 0) (hb : HasDerivAt b br 0)
    (hs : HasDerivAt s ss 0) (h0 : s 0 = 0) (hneg : b 0 < 0)
    (hz : ∀ᶠ t in 𝓝 (0:ℝ), a t + b t * s t = 0) :
    ss = - ar / b 0 := by
  have hz' : HasDerivAt (fun t => a t + b t * s t) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz
  have hi := (ha.add (hb.mul hs)).unique hz'
  rw [h0] at hi
  apply (eq_div_iff hneg.ne).2
  nlinarith

def detSym (a b c d e f : ℝ) : ℝ :=
  a * (d*f - e*e) - b * (b*f - c*e) + c * (b*e - c*d)

/-- General baseline speed N_f, not necessarily affine in C. -/
theorem rank_one (a b d u v k : ℝ) :
    detSym (a+k*u^2) (b+k*u*v) (-k*u) (d+k*v^2) (-k*v) k =
       k * (a*d - b^2) := by
  unfold detSym
  ring

theorem fixed_calibration (a b d u v k α : ℝ) (hα : 0 < α) :
    detSym (-a/α+k*u^2) (-b/α+k*u*v) (-k*u) (-d/α+k*v^2) (-k*v) k =
       k / α^2 * (a*d - b^2) := by
  rw [rank_one]
  field_simp

/-- The infimum need not belong to the access set. -/
theorem access_infimum (S : Set ℝ) (t right : ℝ) (ht : t < right)
    (noEarly : ∀ s ∈ S, t ≤ s)
    (after : ∀ s : ℝ, t < s → s < right → s ∈ S) :
    IsGLB S t := by
  refine ⟨fun _ h => noEarly _ h, ?_⟩
  intro y hy
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min h ht)
  exact (not_lt_of_ge (hy (after x hx (lt_min_iff.mp hx').2))) (lt_min_iff.mp hx').1

theorem saddle_from_box (a b d : ℝ) (ha : 0 < a) (hua : a ≤ 5.50864017)
    (hb : 0.82532036 ≤ b) (hd : d ≤ 0.12352418) :
    a*d-b^2 < -0.000703 ∧ (9/400)*a-(3/10)*b+d < -0.000127 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hd ha.le, sq_nonneg (b-0.82532036)]
  · linarith

/-- A common derivative would have to agree with both traces. -/
theorem not_twice (f b q : Trace) (h : q.val 0 = 0) (hb : 0 < b.val 0)
    (hq : q.slope 0 ≠ 0) (through : ℝ → ℝ)
    (left : EqOn through f.slope (Iic 0))
    (right : EqOn through (deriv (inside f b q)) (Ici 0)) :
    ¬ DifferentiableAt ℝ through 0 := by
  intro ht
  have hl : HasDerivWithinAt through f.accel (Iic 0) 0 :=
    f.dd.hasDerivWithinAt.congr left (left (by simp))
  have hr : HasDerivWithinAt through (f.accel + 2*b.val 0*q.slope 0^2) (Ici 0) 0 :=
    (jump_line f b q h).hasDerivWithinAt.congr right (right (by simp))
  have h₁ := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
  have h₂ := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)] at h₁
  rw [ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)] at h₂
  have : 0 < 2*b.val 0*q.slope 0^2 := by positivity
  linarith

theorem recalibration (a b d u v h k : ℝ) :
    (h*a+k*u^2)*(h*d+k*v^2)-(h*b+k*u*v)^2 =
    h^2*(a*d-b^2)+h*k*(d*u^2-2*b*u*v+a*v^2) := by ring

theorem reversal (a b d u v : ℝ)
    (hd : -0.000704 < a*d-b^2) (hs : a*d-b^2 < 0)
    (hk : 12 < d*u^2-2*b*u*v+a*v^2) :
    (-1000*a)*(-1000*d)-(-1000*b)^2 < 0 ∧
      11296 < (-1000*a+(-1)*u^2)*(-1000*d+(-1)*v^2)-(-1000*b+(-1)*u*v)^2 := by
  constructor
  · linarith
  · rw [recalibration]
    linarith

end Septic.Access
