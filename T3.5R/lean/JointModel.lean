import JointFold
import JointEven

/-! Simultaneous continuation in damping and the three shape parameters. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open WLead

abbrev Coeff := ℝ × ℝ × ℝ
abbrev Arg := ℝ × Coeff
abbrev Point := (Arg × ℝ) × ℝ
def insert (q : Point) : ℝ × Spec :=
  (q.1.1.1,q.1.1.2.1,q.1.1.2.2.1,q.1.1.2.2.2,q.1.2,q.2)
def system (q : Point) := normalized (insert q)
def AtFold (x : Arg) (b z : ℝ) :=
  system ((x,b),z) = 0 ∧ DoubleChart.slope system ((x,b),z) = 0

structure Germ (x : Coeff) (b z : ℝ) (B Z : Arg → ℝ) (A : Coeff → ℝ) (R : Arg → ℝ) : Prop where
  base : B (0,x) = b
  peak : Z (0,x) = z
  smooth : AnalyticAt ℝ B (0,x)
  height : AnalyticAt ℝ Z (0,x)
  solution : ∀ᶠ y in 𝓝 ((0,x) : Arg), AtFold y (B y) (Z y)
  unique : ∀ᶠ q in 𝓝 ((((0,x),b),z) : Point),
    AtFold q.1.1 q.1.2 q.2 ↔ B q.1.1 = q.1.2 ∧ Z q.1.1 = q.2
  evenB : ∀ᶠ y in 𝓝 ((0,x) : Arg), B (reflect y) = B y
  evenZ : ∀ᶠ y in 𝓝 ((0,x) : Arg), Z (reflect y) = Z y
  leading : AnalyticAt ℝ A x
  remainder : AnalyticAt ℝ R (0,x)
  expansion : ∀ᶠ y in 𝓝 ((0,x) : Arg),
    B y = B (0,y.2) + y.1^2*A y.2 + y.1^4*R y

variable {x : Coeff} {b z : ℝ}

def flip (q : Point) : Point := ((reflect q.1.1,q.1.2),q.2)

theorem symmetry (x : Coeff) (b : ℝ) (hz : 0 < z) :
    ∀ᶠ q in 𝓝 ((((0,x),b),z) : Point), system (flip q) = system q := by
  have hc : Continuous (chart ∘ insert) := by unfold chart insert Function.comp; fun_prop
  have hd : ∀ᶠ q in 𝓝 ((((0,x),b),z) : Point), chart (insert q) ∈ VarFlow.domain septic :=
    hc.continuousAt.eventually ((VarFlow.domain_open _).mem_nhds
      (domain_zero _ _ _ _ _ hz))
  filter_upwards [hd,continuousAt_snd.eventually (eventually_gt_nhds hz)] with q hq hi
  exact normal_even hi hq

theorem exists_germ (hz : 0 < z) (h : DoubleZero (cubic x.1 x.2.1 x.2.2) b z) :
    ∃ B Z A R, Germ x b z B Z A R := by
  let r : Arg := (0,x)
  let q : Point := ((r,b),z)
  have ha : ContDiffAt ℝ ω system q :=
    (normal_smooth x.1 x.2.1 x.2.2 b hz).comp (f := insert) q (by unfold insert; fun_prop)
  have he : (fun t => system ((r,b),t)) =ᶠ[𝓝 z] cubic x.1 x.2.1 x.2.2 b := by
    filter_upwards [eventually_gt_nhds hz] with t ht using normal_zero _ _ _ _ ht
  have hb : (fun v => system ((r,v),z)) = fun v => cubic x.1 x.2.1 x.2.2 v z :=
    funext fun _ => normal_zero _ _ _ _ hz
  obtain ⟨B,Z,hB,hZ,hBa,hZa,hs,hu⟩ := DoubleChart.joint ha (he.eq_of_nhds.trans h.root)
    (he.deriv_eq.trans h.stationary) (he.deriv.deriv_eq.trans_ne h.strict)
    (by rw [hb]; exact h.parameter)
  let γ := fun y => ((y,B y),Z y)
  have ht : Tendsto γ (𝓝 r) (𝓝 q) := by
    change Tendsto γ (𝓝 r) (𝓝 ((r,b),z))
    rw [← hB,← hZ]
    exact (continuousAt_id.prodMk hBa.continuousAt).prodMk hZa.continuousAt
  have hr : Tendsto (flip ∘ γ) (𝓝 r) (𝓝 q) := by
    have hc : Continuous flip := by unfold flip reflect; fun_prop
    have hi : flip q = q := by simp [q,r,flip,reflect]
    have hh := (hc.tendsto q).comp ht
    rw [hi] at hh
    exact hh
  have ev : ∀ᶠ y in 𝓝 r, B (reflect y) = B y ∧ Z (reflect y) = Z y := by
    filter_upwards [hs,hr.eventually hu,ht.eventually (symmetry x b hz).eventually_nhds]
      with y hy hk hm
    have hw : (fun u => system ((reflect y,B y),u)) =ᶠ[𝓝 (Z y)]
        (fun u => system ((y,B y),u)) :=
      (show ContinuousAt (fun u => ((y,B y),u)) (Z y) by fun_prop).eventually hm
    exact hk.mp ⟨hw.eq_of_nhds.trans hy.1,hw.deriv_eq.trans hy.2⟩
  have eB := ev.mono fun _ hy => hy.1
  obtain ⟨A,R,hA,hR,hq⟩ := fourth hBa eB
  exact ⟨B,Z,A,R,hB,hZ,hBa,hZa,hs,hu,eB,ev.mono fun _ hy => hy.2,hA,hR,hq⟩

end Rotor.Joint
end
