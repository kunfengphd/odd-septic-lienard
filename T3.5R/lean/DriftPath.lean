import DriftLaw
import WLeadChart

/-! Scaled times on both half flights. The derivatives are those
of the actual analytic flow at every point of the closed interval. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Rotor.Drift
open VarFlow WLead

structure Shape where
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

namespace Shape
def force (D : Shape) (x : ℝ) := D.w*x^7 + D.a*x^5 + D.b*x^3 + D.c*x
def data (D : Shape) (η : ℝ) : Data := ((D.w,η,D.a,D.b,D.c),1/2)
def T (D : Shape) (σ η : ℝ) := duration septic σ (D.data η)
def path (D : Shape) (σ η u : ℝ) :=
  (state septic (u*D.T σ η,peak septic (D.data η))).2
def X (D : Shape) (σ η u : ℝ) := (D.path σ η u).1
def Y (D : Shape) (σ η u : ℝ) := (D.path σ η u).2
def Yend (D : Shape) (σ η : ℝ) := endpoint septic σ (D.data η)

variable {D : Shape} {σ η u : ℝ}

theorem eq_force (D : Shape) (η x : ℝ) :
    friction septic (D.data η).1 x = η * D.force x := by
  simp [friction,septic,high,data,force]

theorem admissible (D : Shape) : D.data 0 ∈ domain septic :=
  domain_zero _ _ _ _ _ one_pos

theorem nearby (D : Shape) : ∀ᶠ η in 𝓝 (0:ℝ), D.data η ∈ domain septic := by
  have hc : ContinuousAt D.data 0 := by unfold data; fun_prop
  exact hc.eventually ((domain_open _).mem_nhds D.admissible)

theorem time_cont (h : Flight septic σ (D.data 0)) : ContinuousAt (D.T σ) 0 :=
  h.smooth.comp (f := D.data) (x := 0) (by unfold data; fun_prop)

theorem path_cont (h : Flight septic σ (D.data 0)) (hu : u ∈ Icc (0:ℝ) 1) :
    ContinuousAt (Function.uncurry (D.path σ)) (0,u) := by
  obtain ⟨g,hg⟩ := h.first.existsPath
  change Segment septic (D.T σ 0) (peak septic (D.data 0)) g at hg
  have ht : ContinuousAt (fun p : ℝ × ℝ => D.T σ p.1) (0,u) :=
    (time_cont h).comp (f := Prod.fst) (x := (0,u)) continuousAt_fst
  have hp : ContinuousAt (fun p : ℝ × ℝ => D.data p.1) (0,u) := by unfold data; fun_prop
  exact ((hg.restrict (scaled_mem hu _)).smooth.1.continuousAt.comp
    (f := fun p : ℝ × ℝ => (p.2*D.T σ p.1,peak septic (D.data p.1))) (x := (0,u))
    ((continuousAt_snd.mul ht).prodMk ((peak_smooth _ h.height).continuousAt.comp
      (f := fun p : ℝ × ℝ => D.data p.1) (x := (0,u)) hp))).snd

theorem ode (h : Flight septic σ (D.data η)) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (D.X σ η) ((D.Y σ η u - η*D.force (D.X σ η u))*D.T σ η) u ∧
    HasDerivAt (D.Y σ η) (-D.X σ η u*D.T σ η) u := by
  obtain ⟨g,hg⟩ := h.first.existsPath
  let z := peak septic (D.data η)
  let τ := D.T σ η
  change Segment septic τ z g at hg
  have hm := scaled_mem hu τ
  have ha := (hg.restrict hm).smooth.2.self_of_nhds.2
  have hk : (state septic (u*τ,z)).1 = (D.data η).1 := by
    rw [(hg.restrict hm).eval]; exact hg.frozen hm
  have hp : HasDerivAt (fun q => (state septic (q,z)).2)
      (D.Y σ η u - η*D.force (D.X σ η u), -D.X σ η u) (u*τ) := by
    have df := (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (u*τ) ha
    change HasDerivAt _ (field septic (state septic (u*τ,z))).2 (u*τ) at df
    simp only [field,hk,eq_force] at df
    exact df
  have dt : HasDerivAt (fun v => v*τ) τ u := by simpa using (hasDerivAt_id' u).mul_const τ
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hp
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hp
  have ex := dx.scomp u dt
  have ey := dy.scomp u dt
  rw [smul_eq_mul,mul_comm] at ex ey
  exact ⟨ex,ey⟩

theorem at_zero (D : Shape) (σ η : ℝ) :
    D.X σ η 0 = 1 ∧ D.Y σ η 0 = η*D.force 1 := by
  unfold X Y path
  rw [zero_mul,state_zero]
  change √(2*(1/2:ℝ)) = 1 ∧ friction septic (D.data η).1 (√(2*(1/2))) = _
  norm_num [eq_force]

theorem at_one (h : Flight septic σ (D.data η)) :
    D.X σ η 1 = 0 ∧ D.Y σ η 1 = D.Yend σ η := by
  unfold X Y path
  rw [one_mul]
  exact ⟨h.first.hit,rfl⟩

end Shape
end Rotor.Drift
end
