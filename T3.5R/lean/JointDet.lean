import JointHessian

/-! An exact analytic remainder for the determinant before physical rescaling. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open Drift

variable {B Z R : Arg → ℝ} {A : Coeff → ℝ} {p : ℝ}

def shift (A : Coeff → ℝ) (R : Arg → ℝ) (x : Arg) (u v : ℝ) :=
  second (liftA A) x u v + x.1^2 * second R x u v

def rest (A : Coeff → ℝ) (R : Arg → ℝ) (x : Arg) :=
  let L := shift A R x
  1152/1715*second R x (-7/8) (35/24) +
    L 1 0 * L 0 1 - ((L 1 1 - L 1 0 - L 0 1)/2)^2

theorem Germ.rest_cont (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ContinuousAt (rest A R) (0,origin p) := by
  have ha : AnalyticAt ℝ (liftA A) (0,origin p) :=
    g.leading.comp (f := Prod.snd) (x := ((0,origin p) : Arg)) analyticAt_snd
  have hc (u v : ℝ) : ContinuousAt (fun x => shift A R x u v) (0,origin p) :=
    (second_cont ha u v).add ((continuousAt_fst.pow 2).mul (second_cont g.remainder u v))
  exact ((continuousAt_const.mul (second_cont g.remainder (-7/8) (35/24))).add
    ((hc 1 0).mul (hc 0 1))).sub
      (((((hc 1 1).sub (hc 1 0)).sub (hc 0 1)).div_const 2).pow 2)

theorem det_algebra {x : Arg} {q : ℝ}
    (he : ∀ u v, second B x u v = 2/35*(5*u+3*v)^2 +
        x.1^2*second (liftA A) x u v + x.1^4*second R x u v)
    (hd : second (liftA A) x (-7/8) (35/24) = (343/301989888)*(2050*q-3000)) :
    det B x = x.1^2 * ((2050*q-3000)/1310720 + x.1^2 * rest A R x) := by
  have had := quadratic (liftA A) x (-7/8) (35/24)
  rw [hd] at had
  unfold cross at had
  unfold det cross rest shift
  rw [quadratic R x (-7/8) (35/24),cross,he 1 1,he 1 0,he 0 1]
  linear_combination -(1152/1715)*x.1^2 * had

theorem Germ.determinant (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ v in 𝓝 (((0:ℝ),p) : ℝ × ℝ),
      det B (curve v) = v.1^2 * ((2050*v.2-3000)/1310720 + v.1^2 * rest A R (curve v)) := by
  have ht : Tendsto curve (𝓝 (0,p)) (𝓝 (0,origin p)) := curve_cont.continuousAt
  filter_upwards [ht.eventually g.expand,continuousAt_snd.eventually g.mean_window,
    continuousAt_snd.eventually g.A_window] with v he hm ha
  apply det_algebra (R := R) _ (ha v.1)
  intro u w
  unfold curve at he
  rw [he,hm]

theorem Germ.det_neg (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) (hp : p ≤ 1) :
    ∀ᶠ v in 𝓝 (((0:ℝ),p) : ℝ × ℝ), 0 < v.1 → det B (curve v) < 0 := by
  let L := fun v : ℝ × ℝ =>
    (2050*v.2-3000)/1310720 + v.1^2 * rest A R (curve v)
  have hc : ContinuousAt L (0,p) := by
    have hr : ContinuousAt (fun v => rest A R (curve v)) (0,p) :=
      g.rest_cont.comp (f := curve) (x := (0,p)) curve_cont.continuousAt
    unfold L
    fun_prop
  have hn : L (0,p) < 0 := by simp only [L]; linarith
  filter_upwards [g.determinant,hc.eventually (eventually_lt_nhds hn)] with v hv h
  intro he
  rw [hv]
  exact mul_neg_of_pos_of_neg (pow_pos he 2) h

theorem Germ.entries (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ x in 𝓝 ((0,origin p) : Arg),
      0 < second B x 1 0 ∧ 0 < cross B x ∧ 0 < second B x 0 1 := by
  have hs (u v : ℝ) : second B (0,origin p) u v = 2/35*(5*u+3*v)^2 := by
    rw [g.expand.self_of_nhds,g.mean_window.self_of_nhds]
    simp
  have hu := second_cont g.smooth 1 0
  have hv := second_cont g.smooth 0 1
  have hw : ContinuousAt (cross B) (0,origin p) :=
    (((second_cont g.smooth 1 1).sub hu).sub hv).div_const 2
  have h₁ : 0 < second B (0,origin p) 1 0 := by rw [hs]; norm_num
  have h₂ : 0 < cross B (0,origin p) := by norm_num [cross,hs]
  have h₃ : 0 < second B (0,origin p) 0 1 := by rw [hs]; norm_num
  exact (hu.eventually (eventually_gt_nhds h₁)).and ((hw.eventually
    (eventually_gt_nhds h₂)).and (hv.eventually (eventually_gt_nhds h₃)))

end Rotor.Joint
end
