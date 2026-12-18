import OddRotateBase

/-! Vary the linear damping coefficient at fixed turning height. A time
derivative of the oriented determinant gives a strictly signed source. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

variable {μ : Model} {t j : ℝ}

theorem solves (hp : available μ.tail (j,z0 μ t)) :
    SolvesAt μ (fun s => Xp μ s t) (fun s => Yp μ s t) j := by
  obtain ⟨f,hf⟩ := hp
  change Segment μ.tail j (z0 μ t) f at hf
  have hd : Along μ.tail (fun s => state μ.tail (s,z0 μ t)) j :=
    hf.smooth.2.self_of_nhds.2
  have he : (state μ.tail (j,z0 μ t)).1 = knobs μ := by
    rw [hf.eval]
    exact hf.frozen right_mem_uIcc
  unfold Along field at hd
  dsimp only at hd
  rw [he] at hd
  have hg := (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt j hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt j hg,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt j hg⟩

theorem local_family (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    ContDiffAt ℝ 2 (Function.uncurry (x μ t)) (j,μ.c) ∧
    ContDiffAt ℝ 2 (Function.uncurry (y μ t)) (j,μ.c) ∧
    ∀ᶠ c in 𝓝 μ.c, SolvesAt (vary μ c) (fun i => x μ t i c) (fun i => y μ t i c) j := by
  have hd : ContDiffAt ℝ ω (data μ t) μ.c := by
    change ContDiffAt ℝ ω (fun c : ℝ => ((μ.ε,μ.a,μ.b,c),t)) μ.c
    fun_prop
  have hz := (peak_smooth (p := (knobs μ,t)) μ.tail hp.hits.1).comp
    (f := data μ t) μ.c hd
  have hn : ContinuousAt (fun c => (j,z0 (vary μ c) t)) μ.c :=
    continuousAt_const.prodMk hz.continuousAt
  have ha : ∀ᶠ c in 𝓝 μ.c, available μ.tail (j,z0 (vary μ c) t) :=
    hn.eventually ((isOpen_available μ.tail).mem_nhds (hp.path hj))
  obtain ⟨f,hf⟩ := hp.path hj
  change Segment μ.tail j (z0 μ t) f at hf
  have hw := hf.smooth.1.comp (f := fun p : ℝ × ℝ => (p.1,z0 (vary μ p.2) t)) (j,μ.c)
    (contDiffAt_fst.prodMk (hz.comp (f := Prod.snd) (j,μ.c) contDiffAt_snd))
  exact ⟨hw.snd.fst.of_le (by simp),hw.snd.snd.of_le (by simp),ha.mono fun c h =>
    solves (μ := vary μ c) h⟩

def slope (μ : Model) (z : ℝ) := μ.ε * polynomial μ (z^2)

theorem dforce (μ : Model) (z : ℝ) : HasDerivAt (force μ) (slope μ z) z :=
  OddJet.friction_derivative _ _ _ _ _ _

theorem varies {g : ℝ → ℝ} (h : DifferentiableAt ℝ g μ.c) :
    HasDerivAt (fun c => force (vary μ c) (g c))
      (slope μ (g μ.c) * deriv g μ.c + μ.ε * g μ.c) μ.c := by
  have H := (dforce μ (g μ.c)).comp μ.c h.hasDerivAt
  have H' := ((((hasDerivAt_id' μ.c).sub_const μ.c).mul h.hasDerivAt).const_mul μ.ε)
  have he : (fun c => force (vary μ c) (g c)) =
      fun c => force μ (g c) + μ.ε * ((c - μ.c) * g c) := by
    funext c
    simp only [force,friction,knobs,vary]
    ring
  rw [he]
  convert! H.add H' using 1
  ring

theorem variation (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    HasDerivAt (fun i => deriv (x μ t i) μ.c)
      (deriv (y μ t j) μ.c -
        (slope μ (Xp μ j t) * deriv (x μ t j) μ.c + μ.ε * Xp μ j t)) j ∧
    HasDerivAt (fun i => deriv (y μ t i) μ.c) (-deriv (x μ t j) μ.c) j := by
  obtain ⟨hx,hy,he⟩ := local_family hp hj
  have hc := (hasFDerivAt_prodMk_right (𝕜 := ℝ) j μ.c).differentiableAt
  have dx : DifferentiableAt ℝ (x μ t j) μ.c := DifferentiableAt.comp
    (g := Function.uncurry (x μ t)) μ.c (hx.differentiableAt (by norm_num)) hc
  have dy : DifferentiableAt ℝ (y μ t j) μ.c := DifferentiableAt.comp
    (g := Function.uncurry (y μ t)) μ.c (hy.differentiableAt (by norm_num)) hc
  have hx' : (fun c => deriv (fun i => x μ t i c) j) =ᶠ[𝓝 μ.c]
      fun c => y μ t j c - force (vary μ c) (x μ t j c) := he.mono fun _ h => h.dx.deriv
  have hy' : (fun c => deriv (fun i => y μ t i c) j) =ᶠ[𝓝 μ.c]
      fun c => -x μ t j c := he.mono fun _ h => h.dy.deriv
  have h₁ := (dy.hasDerivAt.sub (varies (μ := μ) dx)).congr_of_eventuallyEq hx'
  have h₂ := dx.hasDerivAt.neg.congr_of_eventuallyEq hy'
  exact ⟨(Septic.Inverse.mixed_partial hx).congr_deriv h₁.deriv,
    (Septic.Inverse.mixed_partial hy).congr_deriv h₂.deriv⟩

theorem determinant (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    HasDerivAt (W μ t) (-slope μ (Xp μ j t) * W μ t j - μ.ε * (Xp μ j t)^2) j := by
  have hd := hp.ode hj
  obtain ⟨hx,hy⟩ := variation hp hj
  have hvel := hd.dy.sub ((dforce μ (Xp μ j t)).comp j hd.dx)
  convert! (hvel.mul hy).add (hd.dx.mul hx) using 1
  simp only [W,Pi.sub_apply,Function.comp_apply]
  ring

theorem W_turn (μ : Model) (t : ℝ) : W μ t 0 = 0 := by
  have h : x μ t 0 = fun _ => Real.sqrt (2*t) := by
    funext c
    simp only [x,Xp,state_zero,z0,peak]
  rw [W,h]
  simp [Xp,Yp,state_zero,z0,peak,force]

end Rotor.OddRotate
end
