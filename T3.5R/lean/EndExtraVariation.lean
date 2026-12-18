import EndExtraContinuous

/-! A parameter variation restricted to one finite shot. This calculation
never assumes the existence of the opposite crossing. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit

abbrev ShapeStep := ℝ × ℝ × ℝ
def along (μ : Model) (d : ShapeStep) (p : ℝ) : Model :=
  {μ with a := μ.a + p*d.1, b := μ.b + p*d.2.1, c := μ.c + p*d.2.2}
def bump (μ : Model) (d : ShapeStep) (x : ℝ) :=
  μ.ε * (d.1*x^5 + d.2.1*x^3 + d.2.2*x)
def coord (μ : Model) (d : ShapeStep) (t p : ℝ) : Data := (knobs (along μ d p),t)
def X (μ : Model) (d : ShapeStep) (t j p : ℝ) := Xp (along μ d p) j t
def Y (μ : Model) (d : ShapeStep) (t j p : ℝ) := Yp (along μ d p) j t
def W (μ : Model) (d : ShapeStep) (t p j : ℝ) :=
  (Y μ d t j p - force (along μ d p) (X μ d t j p)) * deriv (Y μ d t j) p +
  X μ d t j p * deriv (X μ d t j) p

variable {μ : Model} {d : ShapeStep} {t p s j σ u : ℝ}

theorem coord_smooth (μ : Model) (d : ShapeStep) (t p : ℝ) :
    ContDiffAt ℝ ω (coord μ d t) p := by
  unfold coord knobs along
  fun_prop

theorem data_smooth (ht : 0 < t) (h : available μ.tail (j,z0 (along μ d p) t)) :
    ContDiffAt ℝ 2 (Function.uncurry (X μ d t)) (j,p) ∧
    ContDiffAt ℝ 2 (Function.uncurry (Y μ d t)) (j,p) ∧
    ∀ᶠ c in 𝓝 p, SolvesAt (along μ d c) (fun i => X μ d t i c) (fun i => Y μ d t i c) j := by
  have hz := (peak_smooth (p := coord μ d t p) μ.tail ht).comp
    (f := coord μ d t) p (coord_smooth μ d t p)
  have hn : ContinuousAt (fun c => (j,z0 (along μ d c) t)) p :=
    continuousAt_const.prodMk hz.continuousAt
  have ha : ∀ᶠ c in 𝓝 p, available μ.tail (j,z0 (along μ d c) t) :=
    hn.eventually ((isOpen_available μ.tail).mem_nhds h)
  obtain ⟨f,hf⟩ := h
  change Segment μ.tail j (z0 (along μ d p) t) f at hf
  have hw := hf.smooth.1.comp (f := fun z : ℝ × ℝ => (z.1,z0 (along μ d z.2) t)) (j,p)
    (contDiffAt_fst.prodMk (hz.comp (f := Prod.snd) (j,p) contDiffAt_snd))
  exact ⟨hw.snd.fst.of_le (by simp),hw.snd.snd.of_le (by simp),ha.mono fun c hc =>
    OddRotate.solves (μ := along μ d c) hc⟩

theorem varies (μ : Model) (d : ShapeStep) {g : ℝ → ℝ} (h : DifferentiableAt ℝ g p) :
    HasDerivAt (fun c => force (along μ d c) (g c))
      (OddRotate.slope (along μ d p) (g p) * deriv g p + bump μ d (g p)) p := by
  have H := (OddRotate.dforce (along μ d p) (g p)).comp p h.hasDerivAt
  have hB : DifferentiableAt ℝ (fun q => bump μ d (g q)) p := by unfold bump; fun_prop
  have H' := ((hasDerivAt_id' p).sub_const p).mul hB.hasDerivAt
  have he : (fun c => force (along μ d c) (g c)) =
      fun c => force (along μ d p) (g c) + (c-p) * bump μ d (g c) := by
    funext c
    simp only [force,friction,knobs,along,bump]
    ring
  rw [he]
  convert! H.add H' using 1
  ring

theorem determinant (ht : 0 < t) (ha : available μ.tail (j,z0 (along μ d p) t)) :
    HasDerivAt (W μ d t p) (-OddRotate.slope (along μ d p) (X μ d t j p) * W μ d t p j -
      X μ d t j p * bump μ d (X μ d t j p)) j := by
  obtain ⟨hx,hy,he⟩ := data_smooth ht ha
  have hc := (hasFDerivAt_prodMk_right (𝕜 := ℝ) j p).differentiableAt
  have dx : DifferentiableAt ℝ (X μ d t j) p := DifferentiableAt.comp
    (g := Function.uncurry (X μ d t)) p (hx.differentiableAt (by norm_num)) hc
  have dy : DifferentiableAt ℝ (Y μ d t j) p := DifferentiableAt.comp
    (g := Function.uncurry (Y μ d t)) p (hy.differentiableAt (by norm_num)) hc
  have hx' : (fun c => deriv (fun i => X μ d t i c) j) =ᶠ[𝓝 p]
      fun c => Y μ d t j c - force (along μ d c) (X μ d t j c) := he.mono fun _ h => h.dx.deriv
  have hy' : (fun c => deriv (fun i => Y μ d t i c) j) =ᶠ[𝓝 p]
      fun c => -X μ d t j c := he.mono fun _ h => h.dy.deriv
  have h₁ := (dy.hasDerivAt.sub (varies μ d dx)).congr_of_eventuallyEq hx'
  have h₂ := dx.hasDerivAt.neg.congr_of_eventuallyEq hy'
  have du := (Septic.Inverse.mixed_partial hx).congr_deriv h₁.deriv
  have dv := (Septic.Inverse.mixed_partial hy).congr_deriv h₂.deriv
  have hd := he.self_of_nhds
  have hvel := hd.dy.sub ((OddRotate.dforce (along μ d p) (X μ d t j p)).comp j hd.dx)
  convert! (hvel.mul dv).add (hd.dx.mul du) using 1
  simp only [W,Pi.sub_apply,Function.comp_apply]
  ring

theorem W_zero (μ : Model) (d : ShapeStep) (t p : ℝ) : W μ d t p 0 = 0 := by
  have h : X μ d t 0 = fun _ => Real.sqrt (2*t) := by
    funext c
    simp only [X,Xp,state_zero,z0,peak]
  rw [W,h]
  simp [Y,Yp,state_zero,z0,peak,force]

def half (μ : Model) (d : ShapeStep) (t σ p : ℝ) :=
  (trace μ.tail σ (coord μ d t p))^2/2

theorem end_energy (ht : 0 < t)
    (h : PhysicalHit μ.tail (z0 (along μ d p) t) s u) (hs : 0 < σ*s) :
    HasDerivAt (half μ d t σ) (W μ d t p s) p := by
  let τ := fun c => duration μ.tail σ (coord μ d t c)
  let N := Function.uncurry (Y μ d t)
  have he : τ p = s := duration_eq (physical_iff.mp h).1 hs
  have hd : AnalyticAt ℝ τ p :=
    AnalyticAt.comp (x := p) (f := coord μ d t) (g := duration μ.tail σ)
      (endpoint_regular (p := coord μ d t p) ht h hs).1 (coord_smooth μ d t p).analyticAt
  have av : available μ.tail (s,z0 (along μ d p) t) := (physical_iff.mp h).1.existsPath
  have hn : DifferentiableAt ℝ N (τ p,p) := by
    rw [he]
    exact (data_smooth ht av).2.1.differentiableAt (by norm_num)
  have hx : X μ d t s p = 0 := (physical_iff.mp h).1.hit
  have h₀ : HasDerivAt (fun r => N (r,p)) 0 (τ p) := by
    rw [he]
    have h₁ := (data_smooth ht av).2.2.self_of_nhds.dy
    rw [hx,neg_zero] at h₁
    exact h₁
  have ho := Septic.Endpoint.moving_derivative hn.hasFDerivAt hd.differentiableAt.hasDerivAt h₀
  rw [zero_mul,add_zero,he] at ho
  have hh : Hit μ.tail σ (coord μ d t p) := ⟨s,u,hs,h⟩
  have hc : HasDerivAt (fun q => trace μ.tail σ (coord μ d t q)) (deriv (Y μ d t s) p) p := by
    apply ho.congr_of_eventuallyEq
    filter_upwards [(coord_smooth μ d t p).continuousAt.eventually (hh.open_at ht)] with q hq
    exact ite_eq_left hq
  refine ((hc.pow 2).div_const (2:ℝ)).congr_deriv ?_
  have hv : trace μ.tail σ (coord μ d t p) = Y μ d t s p := by
    rw [trace,ite_eq_left hh,endpoint,show duration μ.tail σ (coord μ d t p) = s from he]
    rfl
  simp only [W,hv,hx,force_zero,sub_zero,zero_mul,add_zero]
  ring

end Rotor.EndTrace
end
