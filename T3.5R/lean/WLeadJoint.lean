import JointModel
import WLeadSmooth
import MCorrectionTilt

/-! Identification of a joint Taylor coefficient by restrictions to
the tilted, fixed-peak family. The identity holds throughout a
neighbourhood in both the compact parameter and the tilt. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open Drift WLead

def origin (p : ℝ) : Coeff := (p,Drift.Compact.a p,Drift.Compact.b p)
def tilted (p u : ℝ) : Coeff := (p,Tilt.a p u,Tilt.b p u)

theorem tilted_zero (p : ℝ) : tilted p 0 = origin p := by
  simp [tilted,origin,Tilt.a,Tilt.b]
theorem intercept_zero (p : ℝ) : Tilt.c p 0 = Drift.Compact.c p := by
  simp [Tilt.c]

variable {B Z : Arg → ℝ} {A : Coeff → ℝ} {R : Arg → ℝ} {p u : ℝ}

structure LocalCoefficient (x : Coeff) (b : ℝ)
    (B Z : Arg → ℝ) (A : Coeff → ℝ) (R : Arg → ℝ) : Prop where
  unique : ∀ᶠ q in 𝓝 ((((0,x),b),1) : Point),
    AtFold q.1.1 q.1.2 q.2 ↔ B q.1.1 = q.1.2 ∧ Z q.1.1 = q.2
  remainder : AnalyticAt ℝ R (0,x)
  expansion : ∀ᶠ y in 𝓝 ((0,x) : Arg),
    B y = B (0,y.2) + y.1^2*A y.2 + y.1^4*R y

theorem Germ.tilt_window (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (p,0), w.2 < 1 ∧
      LocalCoefficient (tilted w.1 w.2) (Tilt.c w.1 w.2) B Z A R := by
  let f := fun w : ℝ × ℝ => ((0,tilted w.1 w.2) : Arg)
  let g := fun w : ℝ × ℝ => (((f w,Tilt.c w.1 w.2),1) : Point)
  have hf : Tendsto f (𝓝 (p,0)) (𝓝 ((0,origin p) : Arg)) := by
    have he : f (p,0) = (0,origin p) := by simp [f,tilted_zero]
    rw [← he]
    apply Continuous.tendsto
    unfold f tilted Tilt.a Tilt.b Drift.Compact.a Drift.Compact.b
    fun_prop
  have hg : Tendsto g (𝓝 (p,0)) (𝓝 ((((0,origin p),Drift.Compact.c p),1) : Point)) := by
    have he : g (p,0) = (((0,origin p),Drift.Compact.c p),1) := by
      simp [g,f,tilted_zero,intercept_zero]
    rw [← he]
    apply Continuous.tendsto
    unfold g f tilted Tilt.a Tilt.b Tilt.c Drift.Compact.a Drift.Compact.b Drift.Compact.c
    fun_prop
  have hu : ∀ᶠ w : ℝ × ℝ in 𝓝 (p,0), w.2 < 1 :=
    continuousAt_snd.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hu,hg.eventually h.unique.eventually_nhds,
    hf.eventually h.remainder.eventually_analyticAt,hf.eventually h.expansion.eventually_nhds]
    with w hw hh hr he
  exact ⟨hw,hh,hr,he⟩

theorem compare_coefficients {g f : ℝ → ℝ} {a b : ℝ}
    (hg : AnalyticAt ℝ g 0) (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ η in 𝓝 (0:ℝ), η^2*a + η^4*g η = b*η^2 + η^4*f η) :
    a = b := by
  have h₁ : AnalyticAt ℝ (fun t => a+t^2*g t) 0 :=
    analyticAt_const.add ((analyticAt_id.pow 2).mul hg)
  have h₂ : AnalyticAt ℝ (fun t => b+t^2*f t) 0 :=
    analyticAt_const.add ((analyticAt_id.pow 2).mul hf)
  have eq : (fun t => t^2*(a+t^2*g t)) =ᶠ[𝓝 (0:ℝ)] fun t => t^2*(b+t^2*f t) := by
    filter_upwards [he] with t ht
    linear_combination ht
  have hs := eq.deriv.deriv_eq
  rw [quadratic_second h₁,quadratic_second h₂] at hs
  simpa using hs

theorem LocalCoefficient.identify
    (h : LocalCoefficient (tilted p u) (Tilt.c p u) B Z A R) (hu : u < 1) :
    B (0,tilted p u) = Tilt.c p u ∧ Z (0,tilted p u) = 1 ∧ A (tilted p u) = Tilt.C p u := by
  obtain ⟨U,V,ht,_⟩ := Tilt.branchC p u hu
  obtain ⟨r,hr⟩ := Tilt.exactC p u hu ht
  obtain ⟨hb,hz,hU,hV,_,_,hc⟩ := ht
  let x := tilted p u
  let f := fun t => ((t,x) : Arg)
  let γ := fun t => (((f t,U t),V t) : Point)
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.prod analyticAt_const
  have hγ : Tendsto γ (𝓝 0) (𝓝 ((((0,x),Tilt.c p u),1) : Point)) := by
    rw [← hb,← hz]
    exact ((hf.continuousAt.prodMk hU.continuousAt).prodMk hV.continuousAt).tendsto
  have hval : ∀ᶠ t in 𝓝 (0:ℝ), B (f t) = U t ∧ Z (f t) = V t := by
    filter_upwards [hγ.eventually h.unique,hc] with t ht hm
    exact ht.mp hm
  have h0 := hval.self_of_nhds
  have he₁ : B (0,x) = Tilt.c p u := h0.1.trans hb
  refine ⟨he₁,h0.2.trans hz,?_⟩
  apply compare_coefficients (h.remainder.comp (f := f) hf) hr.remainder
  filter_upwards [hf.continuousAt.eventually h.expansion,hr.identity,hval] with t ha hb' he
  change B (f t) = B (0,x) + t^2*A x + t^4*R (f t) at ha
  rw [he₁,he.1,hb'] at ha
  dsimp only [Function.comp_apply,x] at *
  linarith

theorem Germ.tilt_joint (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (p,0),
      B (0,tilted w.1 w.2) = Tilt.c w.1 w.2 ∧
      Z (0,tilted w.1 w.2) = 1 ∧ A (tilted w.1 w.2) = Tilt.C w.1 w.2 :=
  h.tilt_window.mono fun _ hw => hw.2.identify hw.1

theorem Germ.tilt_near (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ q in 𝓝 p, (fun u => A (tilted q u)) =ᶠ[𝓝 0] Tilt.C q := by
  have hf : ContinuousAt (fun q => (q,(0:ℝ))) p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hf.eventually h.tilt_joint.eventually_nhds] with q hq
  have hg : ContinuousAt (fun u => (q,u)) (0:ℝ) := continuousAt_const.prodMk continuousAt_id
  exact (hg.eventually hq).mono fun _ he => he.2.2

theorem Germ.tilt (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    (fun u => A (tilted p u)) =ᶠ[𝓝 0] Tilt.C p := h.tilt_near.self_of_nhds

theorem Germ.tilt_second (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    deriv (deriv (fun u => A (tilted p u))) 0 = (343/301989888)*(2050*p-3000) :=
  h.tilt.deriv.deriv_eq.trans (Tilt.C_second p)

theorem Germ.tilt_second_near (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ q in 𝓝 p, deriv (deriv (fun u => A (tilted q u))) 0 = (343/301989888)*(2050*q-3000) :=
  h.tilt_near.mono fun q hq => hq.deriv.deriv_eq.trans (Tilt.C_second q)

theorem Germ.centered (h : Germ (origin p) (Drift.Compact.c p) 1 B Z A R) :
    ∀ᶠ q in 𝓝 p, A (origin q) = Drift.Compact.C q := by
  filter_upwards [h.tilt_near] with q hq
  simpa only [tilted_zero,Tilt.C_zero] using hq.self_of_nhds

end Rotor.Joint
end
