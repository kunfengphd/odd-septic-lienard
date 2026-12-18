import VarBridge
import MGradBase

/-! The monomial direction is inserted into the analytic flow as a
coordinate. The varied tail is not required to satisfy any sign test. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.MGrad
open OddOrbit VarFlow

def ray (μ : Model) (t w : ℝ) : VarFlow.Data := ((w,knobs μ),t)
def root (μ : Model) (n : ℕ) (t w : ℝ) := peak (beam μ.tail n) (ray μ t w)
def X (μ : Model) (t : ℝ) (n : ℕ) (s w : ℝ) :=
  (state (beam μ.tail n) (s,root μ n t w)).2.1
def Y (μ : Model) (t : ℝ) (n : ℕ) (s w : ℝ) :=
  (state (beam μ.tail n) (s,root μ n t w)).2.2

variable {μ : Model} {t s w : ℝ} {n : ℕ}

theorem friction_base (μ : Model) (n : ℕ) (z : ℝ) :
    friction (beam μ.tail n) (0,knobs μ) z = AnalyticFlow.friction μ.tail (knobs μ) z := by
  simp only [friction_beam,zero_mul,mul_zero,add_zero]

theorem initial_ray (hp : live μ t) (n : ℕ) :
    ray μ t 0 ∈ domain (beam μ.tail n) :=
  (same_domain (t := t) (friction_base μ n)).mpr hp

theorem beam_base (hp : live μ t) (hs : s ∈ Icc (L μ t) (R μ t)) (n : ℕ) :
    available (beam μ.tail n) (s,root μ n t 0) ∧
      X μ t n s 0 = Xp μ s t ∧ Y μ t n s 0 = Yp μ s t := by
  obtain ⟨ha,he⟩ := same_state t s (friction_base μ n) (hp.path hs)
  exact ⟨ha,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem beam_ode (ha : available (beam μ.tail n) (s,root μ n t w)) :
    HasDerivAt (fun i => X μ t n i w)
      (Y μ t n s w - (force μ (X μ t n s w) + μ.ε*((w-0)*(X μ t n s w)^(2*n+1)))) s ∧
    HasDerivAt (fun i => Y μ t n i w) (-X μ t n s w) s := by
  obtain ⟨f,hf⟩ := ha
  change Segment (beam μ.tail n) s (root μ n t w) f at hf
  have hd : Along (beam μ.tail n) (fun i => state (beam μ.tail n) (i,root μ n t w)) s :=
    hf.smooth.2.self_of_nhds.2
  have he : (state (beam μ.tail n) (s,root μ n t w)).1 = (w,knobs μ) := by
    rw [hf.eval]
    exact hf.frozen right_mem_uIcc
  unfold Along VarFlow.field at hd
  dsimp only at hd
  rw [he,friction_beam] at hd
  have hg := (ContinuousLinearMap.snd ℝ VarFlow.Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  rw [sub_zero]
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg⟩

theorem ray_smooth (μ : Model) (t : ℝ) : ContDiffAt ℝ ω (ray μ t) 0 := by
  unfold ray
  fun_prop

theorem beam_family (hp : live μ t) (n : ℕ) :
    Family μ t 0 μ.ε n (X μ t n) (Y μ t n) := by
  have hz : ContDiffAt ℝ ω (root μ n t) 0 :=
    (peak_smooth (p := ray μ t 0) (beam μ.tail n) hp.hits.1).comp
      (f := ray μ t) 0 (ray_smooth μ t)
  have hs (s : ℝ) (h : s ∈ Icc (L μ t) (R μ t)) :
      ContDiffAt ℝ 2 (Function.uncurry (X μ t n)) (s,0) ∧
      ContDiffAt ℝ 2 (Function.uncurry (Y μ t n)) (s,0) := by
    obtain ⟨f,hf⟩ := (beam_base hp h n).1
    change Segment (beam μ.tail n) s (root μ n t 0) f at hf
    have hw := hf.smooth.1.comp (f := fun p : ℝ × ℝ => (p.1,root μ n t p.2)) (s,0)
      (contDiffAt_fst.prodMk (hz.comp (f := Prod.snd) (s,0) contDiffAt_snd))
    exact ⟨hw.snd.fst.of_le (by simp),hw.snd.snd.of_le (by simp)⟩
  refine ⟨fun s h => (beam_base hp h n).2.1,fun s h => (beam_base hp h n).2.2,
    fun s h => (hs s h).1,fun s h => (hs s h).2,?_⟩
  intro s h
  have hc : ContinuousAt (fun w => (s,root μ n t w)) 0 :=
    continuousAt_const.prodMk hz.continuousAt
  filter_upwards [hc.eventually ((isOpen_available _).mem_nhds
    (beam_base hp h n).1)] with w hw
  exact beam_ode hw

theorem beam_durations (hp : live μ t) (n : ℕ) :
    DifferentiableAt ℝ (fun w => duration (beam μ.tail n) (-1) (ray μ t w)) 0 ∧
    DifferentiableAt ℝ (fun w => duration (beam μ.tail n) 1 (ray μ t w)) 0 := by
  obtain ⟨_,ht,l,r,u,v,hl,hr,h₁,h₂,_⟩ := initial_ray hp n
  have hL := (endpoint_regular (p := ray μ t 0) ht h₁
    (show 0 < (-1:ℝ)*l by simpa using hl)).1.differentiableAt
  have hR := (endpoint_regular (p := ray μ t 0) ht h₂
    (show 0 < (1:ℝ)*r by simpa using hr)).1.differentiableAt
  have hd := (ray_smooth μ t).analyticAt.differentiableAt
  exact ⟨hL.comp 0 hd,hR.comp 0 hd⟩

theorem beam_derivative (hp : live μ t) (n : ℕ) :
    HasDerivAt (fun w => energy (beam μ.tail n) ((w,knobs μ),t))
      (det μ t 0 (X μ t n) (Y μ t n) (L μ t) -
       det μ t 0 (X μ t n) (Y μ t n) (R μ t)) 0 := by
  obtain ⟨hL,hR⟩ := beam_durations hp n
  exact (beam_family hp n).gap hp (same_duration t (-1) (friction_base μ n))
    (same_duration t 1 (friction_base μ n)) hL hR

end Rotor.MGrad
end
