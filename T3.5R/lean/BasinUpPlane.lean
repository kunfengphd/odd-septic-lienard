import BasinUpPlaneData
import BasinUpGeometry
import BasinRight

/-! Transmission from every point in the physical plane, including
the equilibrium and the two intercepts of the periodic orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {Γ : Set (ℝ × ℝ)} {p : ℝ} {g x y : ℝ → ℝ}

theorem Barrier.positive_side (br : Barrier μ p Γ g) (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : 0 ≤ x 0) :
    (planeScore p g (x 0,y 0) < 0 ∧ ToOrigin x y) ∨
    ∃ s ≥ 0, x s = 0 ∧ 0 < |y s| ∧
      (planeScore p g (x 0,y 0) < 0 ↔ |y s| < p) ∧
      (0 < planeScore p g (x 0,y 0) ↔ p < |y s|) := by
  obtain ⟨hn,hp,_⟩ := br.sign hx (y 0)
  simp only [hn,hp,ToOrigin]
  exact br.transfer h hc ode hx

theorem Barrier.plane (br : Barrier μ p Γ g) (h : coeff μ) (hc : 0 ≤ μ.c) :
    PlaneTransfer μ p (planeScore p g) := by
  intro x y ode
  rcases le_total 0 (x 0) with hx|hx
  · exact br.positive_side h hc ode hx
  have hm := br.positive_side h hc (fun i hi => (ode i hi).central) (neg_nonneg.mpr hx)
  simp only [plane_reflect,abs_neg,neg_eq_zero] at hm
  rcases hm with ⟨hn,hx',hy'⟩|hit
  · exact Or.inl ⟨hn,by simpa only [neg_neg,neg_zero] using hx'.neg,
      by simpa only [neg_neg,neg_zero] using hy'.neg⟩
  exact Or.inr hit

theorem Barrier.domain (br : Barrier μ p Γ g) (h : coeff μ) (hc : 0 ≤ μ.c) :
    PlaneDomain μ p Γ (planeScore p g) := by
  obtain ⟨R,hR,hr⟩ := br.box
  exact PlaneTransfer.domain (μ := μ) (p := p) (F := planeScore p g)
    (br.plane h hc) br.orbit br.top (plane_cont _ br.cont)
    br.origin br.wall ⟨R,hR,fun z hz => hr z hz.le⟩

theorem plane_domain (h : coeff μ) (hc : 0 ≤ μ.c) (hp : p ∈ returnZeros μ) :
    ∃ Γ F, PlaneDomain μ p Γ F := by
  obtain ⟨Γ,g,br⟩ := exists_barrier hp
  exact ⟨Γ,_,br.domain h hc⟩

end Rotor.DGlobal
end
