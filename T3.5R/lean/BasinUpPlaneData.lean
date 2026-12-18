import BasinLimit

/-! Interface for the partition of the physical phase plane.
Negative values describe the bounded side and positive values the
unbounded side. The transfer statements use the absolute ordinate so
that the same section theorem applies after either orientation. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

structure PlaneDomain (μ : Model) (p : ℝ) (Γ : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ℝ) : Prop where
  orbit : Orbit μ Γ
  top : (0,p) ∈ Γ
  cont : Continuous F
  origin : F (0,0) < 0
  boundary : ∀ z, F z = 0 ↔ z ∈ Γ
  bounded : ∃ R > 0, ∀ z, F z < 0 → ‖z‖ < R
  interior : ∀ {x y : ℝ → ℝ}, (∀ i ≥ 0, SolvesAt μ x y i) → F (x 0,y 0) < 0 →
    ToOrigin x y ∨ ∃ s ≥ 0, x s = 0 ∧ |y s| ∈ Ioo 0 p
  edge : ∀ {x y : ℝ → ℝ}, (∀ i ≥ 0, SolvesAt μ x y i) → F (x 0,y 0) = 0 →
    ∃ s ≥ 0, x s = 0 ∧ |y s| = p
  exterior : ∀ {x y : ℝ → ℝ}, (∀ i ≥ 0, SolvesAt μ x y i) → 0 < F (x 0,y 0) →
    ∃ s ≥ 0, x s = 0 ∧ p < |y s|

variable {μ : Model} {p : ℝ} {Γ : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

def PlaneTransfer (μ : Model) (p : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ {x y : ℝ → ℝ}, (∀ i ≥ 0, SolvesAt μ x y i) →
    (F (x 0,y 0) < 0 ∧ ToOrigin x y) ∨
    ∃ s ≥ 0, x s = 0 ∧ 0 < |y s| ∧
      (F (x 0,y 0) < 0 ↔ |y s| < p) ∧ (0 < F (x 0,y 0) ↔ p < |y s|)

theorem PlaneTransfer.domain (h : PlaneTransfer μ p F)
    (orbit : Orbit μ Γ) (top : (0,p) ∈ Γ) (cont : Continuous F)
    (origin : F (0,0) < 0) (boundary : ∀ z, F z = 0 ↔ z ∈ Γ)
    (bounded : ∃ R > 0, ∀ z, F z < 0 → ‖z‖ < R) : PlaneDomain μ p Γ F := by
  refine ⟨orbit,top,cont,origin,boundary,bounded,?_,?_,?_⟩
  · intro x y ode hneg
    rcases h ode with ⟨_,hz⟩|⟨s,hs,hx,hy,h₁,_⟩
    · exact Or.inl hz
    exact Or.inr ⟨s,hs,hx,hy,h₁.mp hneg⟩
  · intro x y ode he
    rcases h ode with ⟨hz,_⟩|⟨s,hs,hx,_,h₁,h₂⟩
    · exact (hz.ne he).elim
    exact ⟨s,hs,hx,le_antisymm (le_of_not_gt fun hh => he.not_gt (h₂.mpr hh))
      (le_of_not_gt fun hh => he.not_lt (h₁.mpr hh))⟩
  · intro x y ode hpos
    rcases h ode with ⟨hz,_⟩|⟨s,hs,hx,_,_,h₂⟩
    · exact (hz.asymm hpos).elim
    exact ⟨s,hs,hx,h₂.mp hpos⟩

end Rotor.DGlobal
end
