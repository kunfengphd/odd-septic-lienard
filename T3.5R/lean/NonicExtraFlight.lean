import DriftLaw
import WLeadChart
import DriftEquation
import DriftEstimate

/-! Scaled times on both half flights. The derivatives are those
of the actual analytic flow at every point of the closed interval. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Rotor.Drift.FlightLaw
open VarFlow WLead

structure Shot where
  l : Tail
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

namespace Shot
def force (D : Shot) (x : ℝ) := high D.l D.w x + D.a*x^5 + D.b*x^3 + D.c*x
def data (D : Shot) (η : ℝ) : Data := ((D.w,η,D.a,D.b,D.c),1/2)
def T (D : Shot) (σ η : ℝ) := duration D.l σ (D.data η)
def path (D : Shot) (σ η u : ℝ) :=
  (state D.l (u*D.T σ η,peak D.l (D.data η))).2
def X (D : Shot) (σ η u : ℝ) := (D.path σ η u).1
def Y (D : Shot) (σ η u : ℝ) := (D.path σ η u).2
def Yend (D : Shot) (σ η : ℝ) := endpoint D.l σ (D.data η)

variable {D : Shot} {σ η u : ℝ}

theorem eq_force (D : Shot) (η x : ℝ) :
    friction D.l (D.data η).1 x = η * D.force x := by
  rfl

theorem admissible (D : Shot) : D.data 0 ∈ domain D.l :=
  domain_zero _ _ _ _ _ one_pos

theorem nearby (D : Shot) : ∀ᶠ η in 𝓝 (0:ℝ), D.data η ∈ domain D.l := by
  have hc : ContinuousAt D.data 0 := by unfold data; fun_prop
  exact hc.eventually ((domain_open _).mem_nhds D.admissible)

theorem time_cont (h : Flight D.l σ (D.data 0)) : ContinuousAt (D.T σ) 0 :=
  h.smooth.comp (f := D.data) (x := 0) (by unfold data; fun_prop)

theorem path_cont (h : Flight D.l σ (D.data 0)) (hu : u ∈ Icc (0:ℝ) 1) :
    ContinuousAt (Function.uncurry (D.path σ)) (0,u) := by
  obtain ⟨g,hg⟩ := h.first.existsPath
  change Segment D.l (D.T σ 0) (peak D.l (D.data 0)) g at hg
  have ht : ContinuousAt (fun p : ℝ × ℝ => D.T σ p.1) (0,u) :=
    (time_cont h).comp (f := Prod.fst) (x := (0,u)) continuousAt_fst
  have hp : ContinuousAt (fun p : ℝ × ℝ => D.data p.1) (0,u) := by unfold data; fun_prop
  exact ((hg.restrict (scaled_mem hu _)).smooth.1.continuousAt.comp
    (f := fun p : ℝ × ℝ => (p.2*D.T σ p.1,peak D.l (D.data p.1))) (x := (0,u))
    ((continuousAt_snd.mul ht).prodMk ((peak_smooth _ h.height).continuousAt.comp
      (f := fun p : ℝ × ℝ => D.data p.1) (x := (0,u)) hp))).snd

theorem ode (h : Flight D.l σ (D.data η)) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (D.X σ η) ((D.Y σ η u - η*D.force (D.X σ η u))*D.T σ η) u ∧
    HasDerivAt (D.Y σ η) (-D.X σ η u*D.T σ η) u := by
  obtain ⟨g,hg⟩ := h.first.existsPath
  let z := peak D.l (D.data η)
  let τ := D.T σ η
  change Segment D.l τ z g at hg
  have hm := scaled_mem hu τ
  have ha := (hg.restrict hm).smooth.2.self_of_nhds.2
  have hk : (state D.l (u*τ,z)).1 = (D.data η).1 := by
    rw [(hg.restrict hm).eval]; exact hg.frozen hm
  have hp : HasDerivAt (fun q => (state D.l (q,z)).2)
      (D.Y σ η u - η*D.force (D.X σ η u), -D.X σ η u) (u*τ) := by
    have df := (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (u*τ) ha
    change HasDerivAt _ (field D.l (state D.l (u*τ,z))).2 (u*τ) at df
    simp only [field,hk,eq_force] at df
    exact df
  have dt : HasDerivAt (fun v => v*τ) τ u := by simpa using (hasDerivAt_id' u).mul_const τ
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hp
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hp
  have ex := dx.scomp u dt
  have ey := dy.scomp u dt
  rw [smul_eq_mul,mul_comm] at ex ey
  exact ⟨ex,ey⟩

theorem at_zero (D : Shot) (σ η : ℝ) :
    D.X σ η 0 = 1 ∧ D.Y σ η 0 = η*D.force 1 := by
  unfold X Y path
  rw [zero_mul,state_zero]
  change √(2*(1/2:ℝ)) = 1 ∧ friction D.l (D.data η).1 (√(2*(1/2))) = _
  norm_num [eq_force]

theorem at_one (h : Flight D.l σ (D.data η)) :
    D.X σ η 1 = 0 ∧ D.Y σ η 1 = D.Yend σ η := by
  unfold X Y path
  rw [one_mul]
  exact ⟨h.first.hit,rfl⟩

end Shot

/-- The energy gap at the unit peak with the analytic normalization. -/
def gap (D : Shot) (η : ℝ) := WLead.H D.l (η,D.w,D.a,D.b,D.c,1) / (π*1/2)

theorem factor (D : Shot) (η : ℝ) :
    energy D.l (D.data η) = η * (π*1/2) * gap D η := by
  unfold gap Shot.data
  rw [H_factor _ _ _ _ _ _ one_pos,mul_assoc]
  exact congrArg (η * ·) (mul_div_cancel₀ _ (by positivity : π*1/2 ≠ 0)).symm


variable {D : Shot} {C σ : ℝ} {P Q S p q s : ℝ → ℝ}

theorem one_side (h : Law D.force C P Q S p q s)
    (h₀ : WLead.Flight D.l σ (D.data 0))
    (hf : ∀ᶠ η in 𝓝 (0:ℝ), WLead.Flight D.l σ (D.data η)) :
    Tendsto (fun η => (D.Yend σ η ^ 2 - 1 + η^2*Q 0) / η^3)
      (𝓝[≠] 0) (𝓝 (C*D.T σ 0)) := by
  let L := C*D.T σ 0
  let g := fun η => residual P Q S η L (D.X σ η) (D.Y σ η)
  let A := fun η u => M p s η (D.X σ η u) * D.T σ η
  let B := fun η u => err D.force P Q S p s η C L (D.T σ η) u (D.X σ η u) (D.Y σ η u)
  have hi : Tendsto (fun η => g η 0) (𝓝[≠] 0) (𝓝 0) := by
    have hl : Tendsto (fun η => η*D.force 1*S 1) (𝓝[≠] 0) (𝓝 0) := by
      have hh : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hh.mul_const (D.force 1)).mul_const (S 1)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    unfold g residual
    rw [(D.at_zero σ η).1,(D.at_zero σ η).2,mul_zero,sub_zero,h.initial hη]
  have hh : ∀ᶠ η in 𝓝[≠] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      HasDerivAt (g η) (A η u*g η u + B η u) u := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hf] with η hη he
    intro u hu
    exact h.residual_rate hη L (Shot.ode he hu).1 (Shot.ode he hu).2
  have ht (u : ℝ) : ContinuousAt (fun v : ℝ × ℝ => D.T σ v.1) (0,u) :=
    (Shot.time_cont h₀).comp (f := Prod.fst) (x := (0,u)) continuousAt_fst
  have hA (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Tendsto (Function.uncurry A) (𝓝 (0,u)) (𝓝 0) := by
    have hx : ContinuousAt (fun v : ℝ × ℝ => D.X σ v.1 v.2) (0,u) :=
      (Shot.path_cont h₀ hu).fst
    have hT := ht u
    have hP := h.contP
    have hS := h.contS
    have ha : ContinuousAt (Function.uncurry A) (0,u) := by
      unfold Function.uncurry A M
      fun_prop
    simpa [Function.uncurry,A,M] using ha.tendsto
  have hB (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Tendsto (Function.uncurry B) (𝓝 (0,u)) (𝓝 0) := by
    have hx : ContinuousAt (fun v : ℝ × ℝ => D.X σ v.1 v.2) (0,u) :=
      (Shot.path_cont h₀ hu).fst
    have hy : ContinuousAt (fun v : ℝ × ℝ => D.Y σ v.1 v.2) (0,u) :=
      (Shot.path_cont h₀ hu).snd
    have hT := ht u
    have hP := h.contP
    have hS := h.contS
    have hp : Continuous P := continuous_iff_continuousAt.mpr fun x => (h.dp x).continuousAt
    have hq : Continuous Q := continuous_iff_continuousAt.mpr fun x => (h.dq x).continuousAt
    have hs : Continuous S := continuous_iff_continuousAt.mpr fun x => (h.ds x).continuousAt
    have hF := h.contF
    have hb : ContinuousAt (Function.uncurry B) (0,u) := by
      unfold Function.uncurry B err M N
      fun_prop
    simpa [Function.uncurry,B,err,M,L] using hb.tendsto
  have he := convergence (g := g) (a := A) (b := B) hi hh hA hB
  have hk : Tendsto (fun η => g η 1 + L) (𝓝[≠] 0) (𝓝 L) := by simpa using he.add_const L
  apply hk.congr'
  filter_upwards [nhdsWithin_le_nhds hf] with η hη
  obtain ⟨e₁,e₂⟩ := Shot.at_one hη
  simp only [g,residual,e₁,e₂,U,h.axisP,h.axisS,mul_zero,add_zero,mul_one,sub_add_cancel]
  ring

theorem drift_limit (h : Law D.force C P Q S p q s) :
    Tendsto (fun η => gap D η/η^2)
      (𝓝[≠] 0) (𝓝 (-C)) := by
  have hf := D.nearby.mono fun _ he => WLead.flights he
  have hh := WLead.flights D.admissible
  have h₁ := one_side h hh.1 (hf.mono fun _ he => he.1)
  have h₂ := one_side h hh.2 (hf.mono fun _ he => he.2)
  obtain ⟨ht,hu⟩ := WLead.times_zero D.l D.w D.a D.b D.c one_pos
  change D.T (-1) 0 = -(π/2) at ht
  change D.T 1 0 = π/2 at hu
  rw [ht] at h₁
  rw [hu] at h₂
  have he := (h₁.sub h₂).div_const π
  rw [show (C * -(π/2) - C * (π/2))/π = -C by field_simp; ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hn : η ≠ 0 := hη
  have hc := factor D η
  change (D.Yend (-1) η^2 - D.Yend 1 η^2)/2 = _ at hc
  field_simp
  linear_combination 2 * hc

end Rotor.Drift.FlightLaw
end
