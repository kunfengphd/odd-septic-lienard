import DriftPath
import DriftEquation
import DriftEstimate

/-! The averaged drift on the two physical half flights. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace Rotor.Drift
open VarFlow

variable {D : Shape} {C σ : ℝ} {P Q S p q s : ℝ → ℝ}

theorem Law.one_side (h : Law D.force C P Q S p q s)
    (h₀ : WLead.Flight WLead.septic σ (D.data 0))
    (hf : ∀ᶠ η in 𝓝 (0:ℝ), WLead.Flight WLead.septic σ (D.data η)) :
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
    exact h.residual_rate hη L (Shape.ode he hu).1 (Shape.ode he hu).2
  have ht (u : ℝ) : ContinuousAt (fun v : ℝ × ℝ => D.T σ v.1) (0,u) :=
    (Shape.time_cont h₀).comp (f := Prod.fst) (x := (0,u)) continuousAt_fst
  have hA (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Tendsto (Function.uncurry A) (𝓝 (0,u)) (𝓝 0) := by
    have hx : ContinuousAt (fun v : ℝ × ℝ => D.X σ v.1 v.2) (0,u) :=
      (Shape.path_cont h₀ hu).fst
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
      (Shape.path_cont h₀ hu).fst
    have hy : ContinuousAt (fun v : ℝ × ℝ => D.Y σ v.1 v.2) (0,u) :=
      (Shape.path_cont h₀ hu).snd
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
  obtain ⟨e₁,e₂⟩ := Shape.at_one hη
  simp only [g,residual,e₁,e₂,U,h.axisP,h.axisS,mul_zero,add_zero,mul_one,sub_add_cancel]
  ring

theorem Law.limit (h : Law D.force C P Q S p q s) :
    Tendsto (fun η => WLead.normalized (η,D.w,D.a,D.b,D.c,1)/η^2)
      (𝓝[≠] 0) (𝓝 (-C)) := by
  have hf := D.nearby.mono fun _ he => WLead.flights he
  have hh := WLead.flights D.admissible
  have h₁ := h.one_side hh.1 (hf.mono fun _ he => he.1)
  have h₂ := h.one_side hh.2 (hf.mono fun _ he => he.2)
  obtain ⟨ht,hu⟩ := WLead.times_zero WLead.septic D.w D.a D.b D.c one_pos
  change D.T (-1) 0 = -(π/2) at ht
  change D.T 1 0 = π/2 at hu
  rw [ht] at h₁
  rw [hu] at h₂
  have he := (h₁.sub h₂).div_const π
  rw [show (C * -(π/2) - C * (π/2))/π = -C by field_simp; ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hn : η ≠ 0 := hη
  have hc := WLead.normal_factor η D.w D.a D.b D.c one_pos
  change (D.Yend (-1) η^2 - D.Yend 1 η^2)/2 = _ at hc
  field_simp
  linear_combination 2 * hc

end Rotor.Drift
end
