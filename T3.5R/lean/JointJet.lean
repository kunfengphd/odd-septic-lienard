import JointModel

/-! Directional second derivatives on the normalized fold surface. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint

def line (x : Arg) (u v r : ℝ) : Arg := (x.1,x.2.1,x.2.2.1+r*u,x.2.2.2+r*v)
def vec (u v : ℝ) : Arg := (0,0,u,v)
def second (B : Arg → ℝ) (x : Arg) (u v : ℝ) :=
  fderiv ℝ (fderiv ℝ B) x (vec u v) (vec u v)

def cross (B : Arg → ℝ) (x : Arg) :=
  (second B x 1 1 - second B x 1 0 - second B x 0 1)/2
def det (B : Arg → ℝ) (x : Arg) :=
  second B x 1 0 * second B x 0 1 - (cross B x)^2

variable {x : Arg} {B : Arg → ℝ}

theorem line_zero (x : Arg) (u v : ℝ) : line x u v 0 = x := by simp [line]
theorem line_derivative (x : Arg) (u v r : ℝ) :
    HasDerivAt (line x u v) (vec u v) r := by
  have hu : HasDerivAt (fun t => x.2.2.1+t*u) u r := by
    simpa using! ((hasDerivAt_id' r).mul_const u).const_add x.2.2.1
  have hv : HasDerivAt (fun t => x.2.2.2+t*v) v r := by
    simpa using! ((hasDerivAt_id' r).mul_const v).const_add x.2.2.2
  exact (hasDerivAt_const r x.1).prodMk
    ((hasDerivAt_const r x.2.1).prodMk (hu.prodMk hv))

theorem along (h : AnalyticAt ℝ B x) (u v : ℝ) :
    AnalyticAt ℝ (B ∘ line x u v) 0 := by
  have hl : ContDiffAt ℝ ω (line x u v) 0 := by unfold line; fun_prop
  exact AnalyticAt.comp (f := line x u v) (by rw [line_zero]; exact h) hl.analyticAt

theorem second_eq (h : AnalyticAt ℝ B x) (u v : ℝ) :
    second B x u v = deriv (deriv (B ∘ line x u v)) 0 := by
  let D := fderiv ℝ B
  let V := vec u v
  have ht : Tendsto (line x u v) (𝓝 0) (𝓝 x) := by
    simpa only [line_zero] using (line_derivative x u v 0).continuousAt.tendsto
  have he : deriv (B ∘ line x u v) =ᶠ[𝓝 0] fun r => D (line x u v r) V := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with r hr
    exact (hr.differentiableAt.hasFDerivAt.comp_hasDerivAt r (line_derivative x u v r)).deriv
  have hd : DifferentiableAt ℝ D x :=
    (h.contDiffAt (n := 2)).fderiv_right (m := 1) le_rfl |>.differentiableAt_one
  have hD : HasDerivAt (D ∘ line x u v) (fderiv ℝ D x V) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq _ (line_derivative x u v 0) (line_zero _ _ _).symm
  have hV : HasDerivAt (fun r => D (line x u v r) V) (second B x u v) 0 := by
    simpa only [map_zero,add_zero] using! hD.clm_apply (hasDerivAt_const 0 V)
  rw [he.deriv_eq,hV.deriv]

theorem second_cont (h : AnalyticAt ℝ B x) (u v : ℝ) :
    ContinuousAt (fun y => second B y u v) x := by
  have hd := (h.contDiffAt (n := 2)).fderiv_right (m := 1) le_rfl
  exact ((hd.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
    continuousAt_const).clm_apply continuousAt_const

theorem quadratic (B : Arg → ℝ) (x : Arg) (u v : ℝ) :
    second B x u v = u^2*second B x 1 0 + 2*u*v*cross B x + v^2*second B x 0 1 := by
  have he (r s : ℝ) : vec r s = r • vec 1 0 + s • vec 0 1 := by ext <;> simp [vec]
  unfold cross second
  rw [he u v,he 1 1]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

theorem split_second {J K : Arg → ℝ} {c : ℝ} {u v : ℝ}
    (h : AnalyticAt ℝ B x) (hj : AnalyticAt ℝ J x) (hk : AnalyticAt ℝ K x)
    (he : B ∘ line x u v =ᶠ[𝓝 0] fun r => J (line x u v r) + c*K (line x u v r)) :
    second B x u v = second J x u v + c*second K x u v := by
  have hj' := along hj u v
  have hk' := along hk u v
  have hh : deriv (B ∘ line x u v) =ᶠ[𝓝 0] fun r =>
      deriv (J ∘ line x u v) r + c * deriv (K ∘ line x u v) r := by
    filter_upwards [he.eventually_nhds,hj'.eventually_analyticAt,hk'.eventually_analyticAt]
      with r hr h₁ h₂
    have hr' : B ∘ line x u v =ᶠ[𝓝 r] fun w => J (line x u v w) + c*K (line x u v w) := hr
    exact hr'.deriv_eq.trans
      (h₁.differentiableAt.hasDerivAt.add (h₂.differentiableAt.hasDerivAt.const_mul c)).deriv
  rw [second_eq h,second_eq hj,second_eq hk,hh.deriv_eq]
  exact (hj'.deriv.differentiableAt.hasDerivAt.add
    (hk'.deriv.differentiableAt.hasDerivAt.const_mul c)).deriv

end Rotor.Joint
end
