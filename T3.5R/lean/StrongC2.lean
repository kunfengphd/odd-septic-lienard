import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strong damping. Analytic reduction of the directional second derivative

The filter may encode joint variation of the coefficients and damping.
The growth variable is a positive constant times ε².  Endpoint data are
separate for the two signed maxima.  All differential hypotheses are local.
-/

open Set Filter
open scoped Topology

noncomputable section
namespace Septic.StrongC2

variable {ι : Type*} {l : Filter ι}

/-- The homogeneous weight multiplies both variation equations. -/
structure Layer where
  a : ℝ
  b : ℝ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  Z : ℝ → ℝ
  J : ℝ → ℝ
  rate : ℝ → ℝ
  drive : ℝ → ℝ
  force : ℝ → ℝ
  order : a ≤ b
  terminal : J b = 1
  positive : ∀ x ∈ Icc a b, 0 < X x ∧ 0 ≤ J x ∧ 0 ≤ rate x
  eqX : ∀ x ∈ Icc a b, HasDerivAt X (drive x) x
  eqY : ∀ x ∈ Icc a b, HasDerivAt Y (-rate x * Y x + force x) x
  eqZ : ∀ x ∈ Icc a b,
    HasDerivAt Z (-rate x * Z x + 2 * rate x * Y x ^ 2 / X x) x
  eqJ : ∀ x ∈ Icc a b, HasDerivAt J (rate x * J x) x

/-- Compare a weighted variation to zero by the sign of its derivative. -/
private theorem compare {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ 0 ≤ v) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro x hx
    obtain ⟨v,hv,_⟩ := h x hx
    exact hv.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨v,hv,_⟩ := h x (interior_subset hx)
    exact hv.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨v,hv,hv'⟩ := h x (interior_subset hx)
    rwa [hv.deriv]

/-- First and second variation control on a turning layer, from the
differential equations, not a terminal estimate. -/
theorem layer_bound (D : Layer) {C : ℝ}
    (hin : |D.Y D.a| ≤ C * D.X D.a)
    (hd : ∀ x ∈ Icc D.a D.b, 0 ≤ D.drive x)
    (hf : ∀ x ∈ Icc D.a D.b, |D.force x| ≤ C * (D.drive x + D.rate x * D.X x))
    (hj : ∀ x ∈ Icc D.a D.b, 0 < D.J x) :
    D.Z D.b ≤ D.J D.a * D.Z D.a + 2*C^2*D.X D.b := by
  have ha : D.a ∈ Icc D.a D.b := ⟨le_rfl,D.order⟩
  have hb : D.b ∈ Icc D.a D.b := ⟨D.order,le_rfl⟩
  have major (s : ℝ) (hs : |s| ≤ 1) (x : ℝ) (hx : x ∈ Icc D.a D.b) :
      s * D.Y x ≤ C * D.X x := by
    have hg : MonotoneOn (fun u => D.J u * (C * D.X u - s * D.Y u)) (Icc D.a D.b) := by
      apply compare
      intro u hu
      refine ⟨_, (D.eqJ u hu).mul (((D.eqX u hu).const_mul C).sub
          ((D.eqY u hu).const_mul s)), ?_⟩
      have hu' : s * D.force u ≤ C * (D.drive u + D.rate u * D.X u) := by
        calc
          _ ≤ |s * D.force u| := le_abs_self _
          _ = |s| * |D.force u| := abs_mul _ _
          _ ≤ 1 * |D.force u| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hf u hu
      linarith only [mul_le_mul_of_nonneg_left hu' (hj u hu).le]
    have hstart : s * D.Y D.a ≤ C * D.X D.a := by
      calc
        _ ≤ |s * D.Y D.a| := le_abs_self _
        _ = |s| * |D.Y D.a| := abs_mul _ _
        _ ≤ 1 * |D.Y D.a| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hin
    have hthis := hg ha hx hx.1
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg (hj D.a ha).le (sub_nonneg.mpr hstart)).trans hthis) (hj x hx))
  have hy (x : ℝ) (hx : x ∈ Icc D.a D.b) : (D.Y x)^2 ≤ C^2 * (D.X x)^2 := by
    have hp := major 1 (by simp) x hx
    have hn := major (-1) (by simp) x hx
    have h₁ : 0 ≤ C * D.X x - D.Y x := by linarith only [hp]
    have h₂ : 0 ≤ C * D.X x + D.Y x := by linarith only [hn]
    linarith only [mul_nonneg h₁ h₂]
  have hz : MonotoneOn (fun u => D.J u * (2*C^2*D.X u - D.Z u)) (Icc D.a D.b) := by
    apply compare
    intro u hu
    refine ⟨_, (D.eqJ u hu).mul (((D.eqX u hu).const_mul (2*C^2)).sub (D.eqZ u hu)), ?_⟩
    obtain ⟨hx,hj',hr⟩ := D.positive u hu
    have hq : 2 * D.rate u * D.Y u ^ 2 / D.X u ≤ 2 * D.rate u * C^2 * D.X u := by
      apply (div_le_iff₀ hx).mpr
      linarith only [mul_le_mul_of_nonneg_left (hy u hu) hr]
    linarith only [mul_le_mul_of_nonneg_left hq hj',
      mul_nonneg hj' (mul_nonneg (sq_nonneg C) (hd u hu))]
  have hh := hz ha hb D.order
  dsimp only at hh
  rw [D.terminal] at hh
  linarith only [hh, mul_nonneg (hj D.a ha).le
    (mul_nonneg (sq_nonneg C) (D.positive D.a ha).1.le)]

/-- Each fixed cut around the turn gives a differential layer and a
remaining compact interval. The errors may depend on the cut. -/
def Layers (l : Filter ι) (z : ι → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∃ err : ι → ℝ,
    Tendsto err l (𝓝 0) ∧ ∀ᶠ i in l, ∃ D : Layer,
      |D.Y D.a| ≤ C * D.X D.a ∧
      (∀ x ∈ Icc D.a D.b, 0 ≤ D.drive x) ∧
      (∀ x ∈ Icc D.a D.b, |D.force x| ≤ C * (D.drive x + D.rate x * D.X x)) ∧
      (∀ x ∈ Icc D.a D.b, 0 < D.J x) ∧
      D.J D.a * D.Z D.a ≤ err i ∧ D.X D.b ≤ ρ + err i ∧ z i ≤ D.Z D.b + err i

/-- The vanishing of the second response on directions tangent to the maximum. -/
theorem flat_limit {z : ι → ℝ} (hs : ∀ᶠ i in l, 0 ≤ z i)
    (h : Layers l z) : Tendsto z l (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hs.mono (fun i hi => ha.trans_le hi)
  · intro a ha
    have hp : 0 < 4*C^2 + 1 := by positivity
    let ρ := a / (4*C^2+1)
    have hρ : 0 < ρ := div_pos ha hp
    have bound : 2*C^2*ρ < a := by
      have hx : ρ * (4*C^2+1) = a := div_mul_cancel₀ _ hp.ne'
      linarith only [hx, ha, hρ]
    obtain ⟨err,he,hw⟩ := hC ρ hρ
    have ht : Tendsto (fun i => err i + 2*C^2*(ρ + err i) + err i) l (𝓝 (2*C^2*ρ)) := by
      simpa using (he.add (tendsto_const_nhds (x := 2*C^2) |>.mul
        ((tendsto_const_nhds (x := ρ)).add he))).add he
    filter_upwards [hw, ht.eventually (gt_mem_nhds bound)] with i hi ht'
    obtain ⟨D,hin,hd,hf,hj,hz,hx,hend⟩ := hi
    have hh := layer_bound D hin hd hf hj
    change err i + 2*C^2*(ρ + err i) + err i < a at ht'
    linarith only [hh,hz,hend,ht',mul_le_mul_of_nonneg_left hx (sq_nonneg C)]

/-- A normalized semi-orbit, parameterized by s = t-h, up to the
section h=t-finish. The curve X, Y, Z and the signed driving polynomial
are fixed *before* a layer cut is chosen. Y and Z vary the profile by
the centered direction with height derivative force. -/
structure PeakArc (g z : ℝ) where
  p : ℝ
  A : ℝ
  B : ℝ
  c : ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  t : ℝ
  finish : ℝ
  hfinish : 0 < finish ∧ finish < t
  X : ℝ → ℝ
  Y : ℝ → ℝ
  Z : ℝ → ℝ
  force : ℝ → ℝ
  drive : ℝ → ℝ
  rate : ℝ → ℝ
  start : X 0 = 0 ∧ Y 0 = 0 ∧ Z 0 = 0
  atZero : ContinuousAt X 0 ∧ ContinuousAt Y 0 ∧ ContinuousAt Z 0
  stop : Z finish = z
  positive : ∀ s ∈ Ioc 0 finish, 0 < X s
  drives : ∀ s ∈ Ioc 0 finish,
    let w := 2*(t-s)
    drive s = (1/g)/X s + σ*(7*p*w^3 + 5*A*w^2 + 3*B*w + c) / Real.sqrt w
  rates : ∀ s ∈ Ioc 0 finish, rate s = (1/g)/X s^2
  dx : ∀ s ∈ Ioc 0 finish, HasDerivAt X (drive s) s
  dy : ∀ s ∈ Ioc 0 finish, HasDerivAt Y (-rate s*Y s + force s) s
  dz : ∀ s ∈ Ioc 0 finish,
    HasDerivAt Z (-rate s*Z s + 2*rate s*Y s^2/X s) s

/-- Local bounds *before* solving the centered second variation.
Only a slope bound is used for transport from the exit to the section. -/
structure Cut {g z : ℝ} (P : PeakArc g z) (C M ρ : ℝ) where
  a : ℝ
  b : ℝ
  J : ℝ → ℝ
  place : 0 < a ∧ a < b ∧ b < P.finish
  length : P.finish-b ≤ M
  terminal : J b = 1
  weight : ∀ s ∈ Icc a b, 0 < J s
  dj : ∀ s ∈ Icc a b, HasDerivAt J (P.rate s * J s) s
  entry : |P.Y a| ≤ C * P.X a
  compression : J a ≤ 1/g^2
  rough : P.Z a ≤ M*g
  advance : ∀ s ∈ Icc a b, 0 ≤ P.drive s
  major : ∀ s ∈ Icc a b, |P.force s| ≤ C*(P.drive s+P.rate s*P.X s)
  exit : P.X b ≤ ρ
  post : ∀ s ∈ Icc b P.finish,
    -P.rate s*P.Z s + 2*P.rate s*P.Y s^2/P.X s ≤ M/g

theorem cut_transport {g z C M ρ : ℝ} {P : PeakArc g z} (D : Cut P C M ρ)
    (hg : 0 < g) (hm : 0 < M) :
    z ≤ P.Z D.b + M^2/g ∧ D.J D.a * P.Z D.a ≤ M/g := by
  have hb := D.place.2.2.le
  have hpos := D.place.1.trans D.place.2.1
  have mono : MonotoneOn (fun s => (M/g)*s - P.Z s) (Icc D.b P.finish) := by
    apply compare
    intro s hs
    have hz := P.dz s ⟨hpos.trans_le hs.1,hs.2⟩
    refine ⟨_, ((hasDerivAt_id' s).const_mul (M/g)).sub hz, ?_⟩
    rw [mul_one]
    exact sub_nonneg.mpr (D.post s hs)
  have h := mono ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  dsimp only at h
  rw [P.stop] at h
  constructor
  · have hh := mul_le_mul_of_nonneg_left D.length (div_pos hm hg).le
    rw [show M/g*M=M^2/g by ring] at hh
    linarith only [hh,h]
  · calc
      _ ≤ D.J D.a*(M*g) := mul_le_mul_of_nonneg_left D.rough
          (D.weight D.a ⟨le_rfl,D.place.2.1.le⟩).le
      _ ≤ 1/g^2*(M*g) := mul_le_mul_of_nonneg_right D.compression (mul_pos hm hg).le
      _ = M/g := by field_simp

def Turning (l : Filter ι) (z : ι → ℝ) : Prop :=
  ∃ (g : ι → ℝ) (arc : ∀ i, PeakArc (g i) (z i)) (C : ℝ),
    Tendsto g l atTop ∧ ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, Nonempty (Cut (arc i) C M ρ)

theorem turning_layers {z : ι → ℝ} (h : Turning l z) : Layers l z := by
  obtain ⟨g,arc,C,hg,hρ⟩ := h
  refine ⟨C,fun ρ hρ' => ?_⟩
  obtain ⟨M,hm,he⟩ := hρ ρ hρ'
  refine ⟨fun i => M/g i + M^2/g i,?_,?_⟩
  · have hi := tendsto_inv_atTop_zero.comp hg
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := M)).mul hi).add
      ((tendsto_const_nhds (x := M^2)).mul hi)
  filter_upwards [he,hg.eventually (eventually_gt_atTop 0)] with i hi hi'
  obtain ⟨D⟩ := hi
  let P := arc i
  have defn (s : ℝ) (hs : s ∈ Icc D.a D.b) : s ∈ Ioc 0 P.finish :=
    ⟨D.place.1.trans_le hs.1,hs.2.trans D.place.2.2.le⟩
  have hh (s : ℝ) (hs : s ∈ Icc D.a D.b) : 0 ≤ P.rate s := by
    rw [P.rates s (defn s hs)]
    exact div_nonneg (div_nonneg zero_le_one hi'.le) (sq_nonneg _)
  let d : Layer := ⟨D.a,D.b,P.X,P.Y,P.Z,D.J,P.rate,P.drive,P.force,D.place.2.1.le,
    D.terminal,fun s hs => ⟨P.positive s (defn s hs),(D.weight s hs).le,hh s hs⟩,
    fun s hs => P.dx s (defn s hs),fun s hs => P.dy s (defn s hs),
    fun s hs => P.dz s (defn s hs),D.dj⟩
  have hu := cut_transport D hi' hm
  have h1 := (div_pos hm hi').le
  have h2 := div_nonneg (sq_nonneg M) hi'.le
  exact ⟨d,D.entry,D.advance,D.major,D.weight,hu.2.trans (le_add_of_nonneg_right h2),
    D.exit.trans (le_add_of_nonneg_right (add_nonneg h1 h2)),
    hu.1.trans (add_le_add_right (le_add_of_nonneg_left h1) _)⟩

section Chain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate a scalar function twice along a curve using local
first derivative information and the derivative of its gradient. -/
theorem second_along {F : V → ℝ} {G : V → V →L[ℝ] ℝ}
    {B : V →L[ℝ] V →L[ℝ] ℝ} {p v : ℝ → V} {a : V}
    (hF : ∀ᶠ s in 𝓝 (0:ℝ), HasFDerivAt F (G (p s)) (p s))
    (hG : HasFDerivAt G B (p 0))
    (hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt p (v s) s)
    (hv : HasDerivAt v a 0) :
    HasDerivAt (deriv (F ∘ p)) (B (v 0) (v 0) + G (p 0) a) 0 := by
  have hh := (hG.comp_hasDerivAt 0 hp.self_of_nhds).clm_apply hv
  apply hh.congr_of_eventuallyEq
  filter_upwards [hF,hp] with s hs ht
  exact (hs.comp_hasDerivAt s ht).deriv

/-- The translated data represent E(h,t;P(·+λ)). The scalar trace
represents the same function along the simultaneous h,t shift. -/
structure Translation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  F : V → ℝ
  G : V → V →L[ℝ] ℝ
  B : V →L[ℝ] V →L[ℝ] ℝ
  p : ℝ → V
  v : ℝ → V
  acc : V
  trace : ℝ → ℝ
  hF : ∀ᶠ s in 𝓝 (0:ℝ), HasFDerivAt F (G (p s)) (p s)
  hG : HasFDerivAt G B (p 0)
  hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt p (v s) s
  hv : HasDerivAt v acc 0
  same : F ∘ p =ᶠ[𝓝 (0:ℝ)] trace
  psd : ∀ x, 0 ≤ B x x
  sym : ∀ x y, B x y = B y x

theorem shift_identity (D : Translation V) :
    D.B (D.v 0) (D.v 0) =
      deriv (deriv D.trace) 0 - D.G (D.p 0) D.acc := by
  have h := (second_along D.hF D.hG D.hp D.hv).deriv
  rw [D.same.deriv.deriv_eq] at h
  exact eq_sub_of_add_eq h.symm

/-- Positive semidefiniteness gives the mixed term estimate directly
from the quadratic form on a two-dimensional plane. -/
theorem mixed_sq (D : Translation V) (x y : V) (hy : 0 < D.B y y) :
    (D.B x y)^2 ≤ D.B x x * D.B y y := by
  have hz := D.psd (D.B y y • x - D.B x y • y)
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, D.sym y x] at hz
  apply le_of_mul_le_mul_left _ hy
  linarith only [hz]

theorem mixed_limit {a b m : ι → ℝ} {B : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hh : ∀ᶠ i in l, (m i)^2 ≤ a i * b i) :
    Tendsto m l (𝓝 0) := by
  have ht : Tendsto (fun i => a i * b i) l (𝓝 0) := by simpa using ha.mul hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hh, ht.eventually (gt_mem_nhds (pow_pos he 2))] with i hi hi'
  change a i * b i < ε^2 at hi'
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra! h
    linarith only [hi, hi', mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -m i + ε by linarith)]
  · by_contra! h
    linarith only [hi, hi', mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m i + ε by linarith)]

/-- Local data for one signed extremum. The drive and the force in
the layer correspond to X' and the slope of the centered perturbation. -/
structure Endpoint (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : Filter ι) (curv slope : ℝ) where
  jet : ι → Translation V
  perturb : ι → V
  curvAt : ι → ℝ
  slopeAt : ι → ℝ
  curvature : curv < 0
  curvLim : Tendsto curvAt l (𝓝 curv)
  slopeLim : Tendsto slopeAt l (𝓝 slope)
  shiftLim : Tendsto (fun i => deriv (deriv (jet i).trace) 0) l (𝓝 0)
  firstLim : Tendsto (fun i => (jet i).G ((jet i).p 0) (jet i).acc) l (𝓝 curv)
  flat : Turning l (fun i =>
    let D := jet i
    let R := perturb i - (slopeAt i / curvAt i) • D.v 0
    D.B R R)

/-- The directional Hessian of the extremum is obtained from the
centered response and the shift identity. -/
theorem endpoint_limit {p q : ℝ} (D : Endpoint V l p q) :
    Tendsto (fun i => (D.jet i).B (D.perturb i) (D.perturb i)) l (𝓝 (-(q^2)/p)) := by
  let c := fun i => D.slopeAt i / D.curvAt i
  let v := fun i => (D.jet i).v 0
  let R := fun i => D.perturb i - c i • v i
  let a := fun i => (D.jet i).B (R i) (R i)
  let b := fun i => (D.jet i).B (v i) (v i)
  let m := fun i => (D.jet i).B (R i) (v i)
  have hc : Tendsto c l (𝓝 (q/p)) := D.slopeLim.div D.curvLim D.curvature.ne
  have ha : Tendsto a l (𝓝 0) :=
    flat_limit (Eventually.of_forall fun i => (D.jet i).psd _) (turning_layers D.flat)
  have hb : Tendsto b l (𝓝 (-p)) := by
    rw [← zero_sub]
    exact (D.shiftLim.sub D.firstLim).congr'
      (Eventually.of_forall fun i => (shift_identity (D.jet i)).symm)
  have hm : Tendsto m l (𝓝 0) := by
    apply mixed_limit ha hb
    filter_upwards [hb.eventually (lt_mem_nhds (neg_pos.mpr D.curvature))] with i hi
    exact mixed_sq (D.jet i) _ _ hi
  have hx : (0:ℝ) + 2*(q/p)*0 + (q/p)^2*(-p) = -(q^2)/p := by
    have hp := D.curvature.ne
    field_simp
    ring
  rw [← hx]
  apply ((ha.add (((tendsto_const_nhds (x := (2:ℝ))).mul hc).mul hm)).add
    ((hc.pow 2).mul hb)).congr'
  apply Eventually.of_forall
  intro i
  change a i + 2*c i*m i + c i^2*b i = _
  dsimp only [a, b, m, R]
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, (D.jet i).sym (v i) (D.perturb i)]
  ring

end Chain

/-- The mixed derivative may be polynomially large relative to the
common peak derivative U. The small denominator is controlled by the
same U. -/
structure SchurData (l : Filter ι) (mixed height : ι → ℝ) where
  growth : ι → ℝ
  U : ι → ℝ
  M : ℝ
  d : ℝ
  dpos : 0 < d
  large : Tendsto growth l atTop
  bounds : ∀ᶠ i in l, 0 < U i ∧ U i ≤ M * Real.exp (-(growth i)) ∧
    d * U i ≤ height i ∧ |mixed i| ≤ M * (growth i)^2 * U i

theorem schur_limit {m h : ι → ℝ} (D : SchurData l m h) :
    Tendsto (fun i => (m i)^2 / h i) l (𝓝 0) := by
  have h₀ : Tendsto (fun i => D.M^2 / D.d * D.M *
      ((D.growth i)^4 * Real.exp (-(D.growth i)))) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := D.M^2 / D.d * D.M) |>.mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp D.large))
  apply squeeze_zero' _ _ h₀
  · filter_upwards [D.bounds] with i hi
    exact div_nonneg (sq_nonneg _) ((mul_pos D.dpos hi.1).le.trans hi.2.2.1)
  · filter_upwards [D.bounds] with i hi
    obtain ⟨hu,hexp,hden,hm⟩ := hi
    have hd := D.dpos
    have hsq : m i ^ 2 ≤ (D.M * D.growth i ^ 2 * D.U i)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    calc
      _ ≤ (D.M * D.growth i ^ 2 * D.U i)^2 / (D.d * D.U i) :=
        div_le_div₀ (sq_nonneg _) hsq (mul_pos hd hu) hden
      _ = (D.M^2/D.d * D.growth i ^ 4) * D.U i := by
        field_simp
      _ ≤ (D.M^2/D.d * D.growth i ^ 4) * (D.M * Real.exp (-(D.growth i))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = D.M^2 / D.d * D.M * ((D.growth i)^4 * Real.exp (-(D.growth i))) := by ring

section Fold

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The curve in the variables (a,b,c,t) has velocity w + v tDir.
Only c and t accelerate along an affine line in the (a,b) plane.
The two local equations are H = H_t = 0. -/
structure FoldCurve (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  H : W → ℝ
  G : W → W →L[ℝ] ℝ
  B : W →L[ℝ] W →L[ℝ] ℝ
  path : ℝ → W
  speed : ℝ → W
  cDir : W
  tDir : W
  w : W
  v : ℝ
  accC : ℝ
  accT : ℝ
  first : speed 0 = w + v • tDir
  hH : ∀ᶠ s in 𝓝 (0:ℝ), HasFDerivAt H (G (path s)) (path s)
  hG : HasFDerivAt G B (path 0)
  hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt path (speed s) s
  hv : HasDerivAt speed (accC • cDir + accT • tDir) 0
  closed : ∀ᶠ s in 𝓝 (0:ℝ), H (path s) = 0
  stationary : ∀ᶠ s in 𝓝 (0:ℝ), G (path s) tDir = 0
  sym : B tDir w = B w tDir

/-- Eliminate the peak acceleration and the peak velocity by differentiating
the two equations on the implicit curve. -/
theorem eliminate_peak (D : FoldCurve W)
    (ht : 0 < D.B D.tDir D.tDir) (hc : 0 < D.G (D.path 0) D.cDir) :
    D.accC = (-D.B D.w D.w + (D.B D.w D.tDir)^2 / D.B D.tDir D.tDir)
      / D.G (D.path 0) D.cDir := by
  have hzero : D.H ∘ D.path =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := D.closed
  have ha := (second_along D.hH D.hG D.hp D.hv).deriv
  rw [hzero.deriv.deriv_eq] at ha
  have hfirst : HasDerivAt (fun s => D.G (D.path s) D.tDir)
      (D.B (D.speed 0) D.tDir) 0 := by
    simpa using ((D.hG.comp_hasDerivAt 0 D.hp.self_of_nhds).clm_apply
      (hasDerivAt_const (0:ℝ) D.tDir))
  have hz : (fun s => D.G (D.path s) D.tDir) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := D.stationary
  have hb := hfirst.deriv
  rw [hz.deriv_eq] at hb
  simp only [deriv_const', D.first, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    D.sym, D.stationary.self_of_nhds, mul_zero, add_zero] at ha hb
  apply (eq_div_iff hc.ne').mpr
  have hm : D.B D.w D.tDir = -D.v * D.B D.tDir D.tDir := by linarith only [hb]
  rw [hm] at ha ⊢
  have hq : (-D.v * D.B D.tDir D.tDir)^2 / D.B D.tDir D.tDir =
      D.v^2 * D.B D.tDir D.tDir := by
    field_simp
  rw [hq]
  linarith only [ha]

/-- The compact transport from the fixed section to the axis. A Lipschitz
factor times the reciprocal growth parameter bounds the second variation
error of the signed difference. -/
def AxisError (l : Filter ι) (growth err : ι → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, |err i| ≤ C / growth i

theorem axis_limit {x err : ι → ℝ} (hx : Tendsto x l atTop)
    (he : AxisError l x err) : Tendsto err l (𝓝 0) := by
  obtain ⟨C,hC⟩ := he
  apply (tendsto_zero_iff_abs_tendsto_zero err).mpr
  apply squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) hC
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hx)

/-- Strong-limit directional formula. The actual second derivative is the
coefficient acceleration of the fold curve. Each sign has its own branch,
with forcing variations centered at the respective running extremum. -/
theorem fold_direction_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {pA qA pB qB c₀ : ℝ} (A : Endpoint V l pA qA) (B : Endpoint V l pB qB)
    (D : ι → FoldCurve W)
    (S : SchurData l (fun i => (D i).B (D i).w (D i).tDir)
      (fun i => (D i).B (D i).tDir (D i).tDir))
    (hc : 0 < c₀)
    (hG : Tendsto (fun i => (D i).G ((D i).path 0) (D i).cDir) l (𝓝 c₀))
    (haxis : AxisError l S.growth (fun i =>
      (D i).B (D i).w (D i).w -
       ((A.jet i).B (A.perturb i) (A.perturb i) - (B.jet i).B (B.perturb i) (B.perturb i)))) :
    Tendsto (fun i => (D i).accC) l (𝓝 ((qA^2/pA - qB^2/pB)/c₀)) := by
  have h := ((endpoint_limit A).sub (endpoint_limit B)).add (axis_limit S.large haxis)
  have ht := (h.neg.add (schur_limit S)).div hG hc.ne'
  have heq : (-(-(qA^2)/pA - -(qB^2)/pB + 0) + 0)/c₀ =
      ((qA^2/pA - qB^2/pB)/c₀) := by ring
  rw [← heq]
  apply ht.congr'
  filter_upwards [S.bounds, hG.eventually (lt_mem_nhds hc)] with i hi hi'
  have hh := eliminate_peak (D i) (lt_of_lt_of_le (mul_pos S.dpos hi.1) hi.2.2.1) hi'
  rw [hh]
  simp only [Pi.div_apply]
  ring

end Fold
end Septic.StrongC2
end

#print axioms Septic.StrongC2.layer_bound
#print axioms Septic.StrongC2.flat_limit
#print axioms Septic.StrongC2.second_along
#print axioms Septic.StrongC2.shift_identity
#print axioms Septic.StrongC2.mixed_sq
#print axioms Septic.StrongC2.mixed_limit
#print axioms Septic.StrongC2.endpoint_limit
#print axioms Septic.StrongC2.schur_limit
#print axioms Septic.StrongC2.eliminate_peak
#print axioms Septic.StrongC2.axis_limit
#print axioms Septic.StrongC2.fold_direction_limit

