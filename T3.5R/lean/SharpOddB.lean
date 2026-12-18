import OddSection
import OddFold

/-! Variation in the cubic damping coefficient at fixed linear coefficient
and fixed peak height. The source in the determinant equation is -ε x⁴. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.DBeam
open OddOrbit

def varyB (μ : Model) (b : ℝ) : Model := { μ with b := b }
def x (μ : Model) (t j b : ℝ) := Xp (varyB μ b) j t
def y (μ : Model) (t j b : ℝ) := Yp (varyB μ b) j t
def W (μ : Model) (t j : ℝ) :=
  (Yp μ j t - force μ (Xp μ j t)) * deriv (y μ t j) μ.b + Xp μ j t * deriv (x μ t j) μ.b
def gap (μ : Model) (t b : ℝ) := AnalyticFlow.energy μ.tail (knobs (varyB μ b),t)
def data (μ : Model) (t b : ℝ) : AnalyticFlow.Data := (knobs (varyB μ b),t)

theorem analytic_data (μ : Model) (t : ℝ) : AnalyticAt ℝ (data μ t) μ.b := by
  have h : ContDiffAt ℝ ω (fun b : ℝ => ((μ.ε,μ.a,b,μ.c),t)) μ.b := by fun_prop
  exact h.analyticAt

variable {μ : Model} {t j σ u : ℝ}

theorem local_family (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    ContDiffAt ℝ 2 (Function.uncurry (x μ t)) (j,μ.b) ∧
    ContDiffAt ℝ 2 (Function.uncurry (y μ t)) (j,μ.b) ∧
    ∀ᶠ b in 𝓝 μ.b, SolvesAt (varyB μ b) (fun i => x μ t i b) (fun i => y μ t i b) j := by
  have hd : ContDiffAt ℝ ω (data μ t) μ.b := by
    change ContDiffAt ℝ ω (fun b : ℝ => ((μ.ε,μ.a,b,μ.c),t)) μ.b
    fun_prop
  have hz := (peak_smooth (p := (knobs μ,t)) μ.tail hp.hits.1).comp
    (f := data μ t) μ.b hd
  have hn : ContinuousAt (fun b => (j,z0 (varyB μ b) t)) μ.b :=
    continuousAt_const.prodMk hz.continuousAt
  have ha : ∀ᶠ b in 𝓝 μ.b, available μ.tail (j,z0 (varyB μ b) t) :=
    hn.eventually ((isOpen_available μ.tail).mem_nhds (hp.path hj))
  obtain ⟨f,hf⟩ := hp.path hj
  change Segment μ.tail j (z0 μ t) f at hf
  have hw := hf.smooth.1.comp (f := fun p : ℝ × ℝ => (p.1,z0 (varyB μ p.2) t)) (j,μ.b)
    (contDiffAt_fst.prodMk (hz.comp (f := Prod.snd) (j,μ.b) contDiffAt_snd))
  exact ⟨hw.snd.fst.of_le (by simp),hw.snd.snd.of_le (by simp),ha.mono fun b h =>
    OddRotate.solves (μ := varyB μ b) h⟩

def slope (μ : Model) (z : ℝ) := μ.ε * polynomial μ (z^2)

theorem dforce (μ : Model) (z : ℝ) : HasDerivAt (force μ) (slope μ z) z :=
  OddJet.friction_derivative _ _ _ _ _ _

theorem varies {g : ℝ → ℝ} (h : DifferentiableAt ℝ g μ.b) :
    HasDerivAt (fun b => force (varyB μ b) (g b))
      (slope μ (g μ.b) * deriv g μ.b + μ.ε * (g μ.b)^3) μ.b := by
  have H := (dforce μ (g μ.b)).comp μ.b h.hasDerivAt
  have H' := ((((hasDerivAt_id' μ.b).sub_const μ.b).mul (h.hasDerivAt.pow 3)).const_mul μ.ε)
  have he : (fun b => force (varyB μ b) (g b)) =
      fun b => force μ (g b) + μ.ε * ((b - μ.b) * (g b)^3) := by
    funext b
    simp only [force,friction,knobs,varyB]
    ring
  rw [he]
  convert! H.add H' using 1
  simp

theorem variation (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    HasDerivAt (fun i => deriv (x μ t i) μ.b)
      (deriv (y μ t j) μ.b -
        (slope μ (Xp μ j t) * deriv (x μ t j) μ.b + μ.ε * (Xp μ j t)^3)) j ∧
    HasDerivAt (fun i => deriv (y μ t i) μ.b) (-deriv (x μ t j) μ.b) j := by
  obtain ⟨hx,hy,he⟩ := local_family hp hj
  have hc := (hasFDerivAt_prodMk_right (𝕜 := ℝ) j μ.b).differentiableAt
  have dx : DifferentiableAt ℝ (x μ t j) μ.b := DifferentiableAt.comp
    (g := Function.uncurry (x μ t)) μ.b (hx.differentiableAt (by norm_num)) hc
  have dy : DifferentiableAt ℝ (y μ t j) μ.b := DifferentiableAt.comp
    (g := Function.uncurry (y μ t)) μ.b (hy.differentiableAt (by norm_num)) hc
  have hx' : (fun b => deriv (fun i => x μ t i b) j) =ᶠ[𝓝 μ.b]
      fun b => y μ t j b - force (varyB μ b) (x μ t j b) := he.mono fun _ h => h.dx.deriv
  have hy' : (fun b => deriv (fun i => y μ t i b) j) =ᶠ[𝓝 μ.b]
      fun b => -x μ t j b := he.mono fun _ h => h.dy.deriv
  have h₁ := (dy.hasDerivAt.sub (varies (μ := μ) dx)).congr_of_eventuallyEq hx'
  have h₂ := dx.hasDerivAt.neg.congr_of_eventuallyEq hy'
  exact ⟨(Septic.Inverse.mixed_partial hx).congr_deriv h₁.deriv,
    (Septic.Inverse.mixed_partial hy).congr_deriv h₂.deriv⟩

theorem determinant (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    HasDerivAt (W μ t) (-slope μ (Xp μ j t) * W μ t j - μ.ε * ((Xp μ j t)^2)^2) j := by
  have hd := hp.ode hj
  obtain ⟨hx,hy⟩ := variation hp hj
  have hvel := hd.dy.sub ((dforce μ (Xp μ j t)).comp j hd.dx)
  convert! (hvel.mul hy).add (hd.dx.mul hx) using 1
  simp only [W,Pi.sub_apply,Function.comp_apply]
  ring

theorem W_turn (μ : Model) (t : ℝ) : W μ t 0 = 0 := by
  have h : x μ t 0 = fun _ => Real.sqrt (2*t) := by
    funext b
    simp only [x,Xp,state_zero,z0,peak]
  rw [W,h]
  simp [Xp,Yp,state_zero,z0,peak,force]

theorem end_ordinate (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t))
    (h : PhysicalHit μ.tail (z0 μ t) j u) (hs : 0 < σ*j) :
    HasDerivAt (fun b => endpoint μ.tail σ (data μ t b)) (deriv (y μ t j) μ.b) μ.b := by
  let τ := fun b => duration μ.tail σ (data μ t b)
  let N := Function.uncurry (y μ t)
  have he : τ μ.b = j := duration_eq (physical_iff.mp h).1 hs
  have ht : AnalyticAt ℝ τ μ.b :=
    AnalyticAt.comp (x := μ.b) (f := data μ t) (g := duration μ.tail σ)
      (endpoint_regular (p := (knobs μ,t)) hp.hits.1 h hs).1 (analytic_data μ t)
  have hn : DifferentiableAt ℝ N (τ μ.b,μ.b) := by
    rw [he]
    have hdata : ContDiffAt ℝ ω (fun p : ℝ × ℝ => data μ t p.2) (j,μ.b) :=
      (analytic_data μ t).contDiffAt.comp (j,μ.b) contDiffAt_snd
    have hz : ContDiffAt ℝ ω (fun p : ℝ × ℝ => peak μ.tail (data μ t p.2)) (j,μ.b) :=
      ContDiffAt.comp (g := peak μ.tail) (f := fun p : ℝ × ℝ => data μ t p.2) (j,μ.b)
        (peak_smooth (p := (knobs μ,t)) μ.tail hp.hits.1) hdata
    have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1,peak μ.tail (data μ t p.2)))
        (j,μ.b) := (contDiffAt_fst.prodMk hz).analyticAt.differentiableAt
    exact ((state_analytic (hp.path hj)).differentiableAt.comp (j,μ.b) hc).snd.snd
  have hx : Xp μ j t = 0 := (physical_iff.mp h).1.hit
  have hd : HasDerivAt (fun r => N (r,μ.b)) 0 (τ μ.b) := by
    rw [he]
    have d := (hp.ode hj).dy
    rw [hx,neg_zero] at d
    exact d
  have ho := Septic.Endpoint.moving_derivative hn.hasFDerivAt ht.differentiableAt.hasDerivAt hd
  rw [zero_mul,add_zero,he] at ho
  exact ho

theorem end_gap (hp : live μ t) :
    HasDerivAt (gap μ t) (W μ t (L μ t) - W μ t (R μ t)) μ.b := by
  have e := hp.excursion
  have hle := (e.left.trans e.right).le
  have du := end_ordinate hp (left_mem_Icc.mpr hle) e.contacts.1
    (show 0 < (-1:ℝ) * L μ t by simpa using e.left)
  have dv := end_ordinate hp (right_mem_Icc.mpr hle) e.contacts.2
    (show 0 < (1:ℝ) * R μ t by simpa using e.right)
  refine (((du.pow 2).sub (dv.pow 2)).div_const (2:ℝ)).congr_deriv ?_
  change ((2:ℝ) * (Yp μ (L μ t) t) ^ (2-1) * deriv (y μ t (L μ t)) μ.b -
    2 * (Yp μ (R μ t) t) ^ (2-1) * deriv (y μ t (R μ t)) μ.b) / 2 = _
  simp only [W,e.start,e.finish,force_zero,sub_zero,zero_mul,add_zero]
  ring

theorem W_sign (hp : live μ t) : 0 < W μ t (L μ t) ∧ W μ t (R μ t) < 0 := by
  have e := hp.excursion
  have hc : Continuous (slope μ) := by
    have ht := (OddJet.smooth_T μ.tail).continuous
    unfold slope polynomial OddJet.P
    fun_prop
  have hx : ContinuousOn (fun j => Xp μ j t) (Icc (L μ t) (R μ t)) :=
    fun _ hj => (hp.ode hj).dx.continuousAt.continuousWithinAt
  exact OddRotate.split_sign (x := fun j => (Xp μ j t)^2)
    (f := fun j => -slope μ (Xp μ j t)) e.left e.right μ.positive
    (fun _ hj => pow_pos (e.positive _ hj) 2)
    (hc.comp_continuousOn hx).neg (W_turn μ t) (fun _ hj => determinant hp hj)

theorem transverseB (hp : live μ t) : 0 < deriv (fun b => E (varyB μ b) t) μ.b := by
  change 0 < deriv (gap μ t) μ.b
  rw [(end_gap hp).deriv]
  exact sub_pos.mpr ((W_sign hp).2.trans (W_sign hp).1)

end Rotor.DBeam
end
