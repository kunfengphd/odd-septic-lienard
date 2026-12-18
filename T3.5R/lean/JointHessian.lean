import JointJet
import WLeadJoint
import MMean

/-! Differentiating the analytic remainder twice, including the
degenerate direction of the averaged Hessian. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open Drift

variable {B Z R : Arg → ℝ} {A : Coeff → ℝ} {p : ℝ}

def liftA (A : Coeff → ℝ) (x : Arg) := A x.2
def frozen (B : Arg → ℝ) (x : Arg) := B (0,x.2)
def curve (v : ℝ × ℝ) : Arg := (v.1,origin v.2)

theorem curve_cont : Continuous curve := by
  unfold curve origin Drift.Compact.a Drift.Compact.b
  fun_prop

theorem germ_line {x : Arg} {P : Arg → Prop} (he : ∀ᶠ y in 𝓝 x, P y) (u v : ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), P (line x u v r) := by
  have ht : Tendsto (line x u v) (𝓝 0) (𝓝 x) := by
    simpa only [line_zero] using (line_derivative x u v 0).continuousAt.tendsto
  exact ht.eventually he

theorem Germ.expand (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ x in 𝓝 ((0,origin p) : Arg), ∀ u v,
      second B x u v = second (frozen B) x u v +
        x.1^2*second (liftA A) x u v + x.1^4*second R x u v := by
  let K := fun y : Arg => liftA A y + y.1^2*R y
  have hA : AnalyticAt ℝ (liftA A) (0,origin p) :=
    g.leading.comp (f := Prod.snd) (x := ((0,origin p) : Arg)) analyticAt_snd
  have hK : AnalyticAt ℝ K (0,origin p) :=
    hA.add ((analyticAt_fst.pow 2).mul g.remainder)
  have hJ : AnalyticAt ℝ (frozen B) (0,origin p) :=
    g.smooth.comp (f := fun y : Arg => ((0,y.2) : Arg)) (x := ((0,origin p) : Arg))
      (analyticAt_const.prod analyticAt_snd)
  filter_upwards [g.expansion.eventually_nhds,g.smooth.eventually_analyticAt,
    hJ.eventually_analyticAt,hK.eventually_analyticAt,hA.eventually_analyticAt,
    g.remainder.eventually_analyticAt] with x hx hB hj hk ha hr
  intro u v
  have h₁ : B ∘ line x u v =ᶠ[𝓝 0] fun r =>
      frozen B (line x u v r) + x.1^2*K (line x u v r) := by
    filter_upwards [germ_line hx u v] with r he
    rw [Function.comp_apply,he]
    simp only [frozen,K,liftA,line]
    ring
  have h₂ : K ∘ line x u v =ᶠ[𝓝 0] fun r =>
      liftA A (line x u v r) + x.1^2*R (line x u v r) := .of_forall fun _ => rfl
  rw [split_second hB hj hk h₁,split_second hk ha hr h₂]
  ring

theorem Germ.mean_window (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ q in 𝓝 p, ∀ η u v : ℝ,
      second (frozen B) (η,origin q) u v = 2/35*(5*u+3*v)^2 := by
  have ht : ContinuousAt (fun q => ((0,origin q) : Arg)) p :=
    curve_cont.continuousAt.comp (f := fun q => ((0,q) : ℝ × ℝ))
      (x := p) (continuousAt_const.prodMk continuousAt_id)
  have hk : ContinuousAt (fun q => (q,(0:ℝ))) p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually g.smooth.eventually_analyticAt,
    ht.eventually g.height.eventually_analyticAt,ht.eventually g.solution.eventually_nhds,
    hk.eventually g.tilt_joint] with q hB hZ hs hh
  have he : Z (0,origin q) = 1 := by simpa only [tilted_zero] using hh.2.1
  intro η u v
  let x : Arg := (0,origin q)
  have hJ : AnalyticAt ℝ (frozen B) (η,origin q) :=
    hB.comp (f := fun y : Arg => ((0,y.2) : Arg)) (x := ((η,origin q) : Arg))
      (analyticAt_const.prod analyticAt_snd)
  rw [second_eq hJ]
  have hZ' := along hZ u v
  apply mean (p := q) (u := u) (v := v) (along hB u v) hZ'
    (by simpa only [Function.comp_apply,line_zero] using he)
  have hpos : 0 < (Z ∘ line x u v) 0 := by simp [x,line_zero,he]
  filter_upwards [germ_line hs u v,hZ'.continuousAt.eventually (eventually_gt_nhds hpos)]
    with r hr hz
  let y := line x u v r
  have e : (fun s => system ((y,B y),s)) =ᶠ[𝓝 (Z y)]
      WLead.cubic q (Drift.Compact.a q+r*u) (Drift.Compact.b q+r*v) (B y) := by
    filter_upwards [eventually_gt_nhds hz] with s h using WLead.normal_zero _ _ _ _ h
  exact ⟨e.eq_of_nhds.symm.trans hr.1,e.deriv_eq.symm.trans hr.2⟩

theorem Germ.A_window (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ q in 𝓝 p, ∀ η : ℝ,
      second (liftA A) (η,origin q) (-7/8) (35/24) = (343/301989888)*(2050*q-3000) := by
  have ht : ContinuousAt origin p := by unfold origin Drift.Compact.a Drift.Compact.b; fun_prop
  filter_upwards [ht.eventually g.leading.eventually_analyticAt,g.tilt_second_near] with q hq h
  intro η
  have hA : AnalyticAt ℝ (liftA A) (η,origin q) :=
    hq.comp (f := Prod.snd) (x := ((η,origin q) : Arg)) analyticAt_snd
  have he : liftA A ∘ line (η,origin q) (-7/8) (35/24) = fun u => A (tilted q u) := by
    funext u
    apply congrArg A
    unfold line origin tilted Tilt.a Tilt.b
    simp only
    congr 2 <;> ring
  rw [second_eq hA,he,h]

end Rotor.Joint
end
