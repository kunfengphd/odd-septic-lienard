import TurnBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The derivative of the moving fold uses stationarity in peak height.
The partial strength derivative uses a frozen-height slice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

abbrev Point := ℝ × ℝ × ℝ

variable {D : Point → ℝ} {t C γ β : ℝ → ℝ} {E : ℝ}

def dc (D : Point → ℝ) (t C : ℝ → ℝ) (E : ℝ) :=
  fderiv ℝ D (t E,C E,E) (0,1,0)

structure Neutral (D : Point → ℝ) (t C γ β : ℝ → ℝ) (E : ℝ) : Prop where
  smooth : DifferentiableAt ℝ D (t E,C E,E)
  height : DifferentiableAt ℝ t E
  fold : DifferentiableAt ℝ C E
  flat : fderiv ℝ D (t E,C E,E) (1,0,0) = 0
  along : ∀ᶠ e in 𝓝 E, D (t e,C e,e) = 0
  frozen : ∀ᶠ e in 𝓝 E, D (t E,C E,e) = γ e - β e

theorem Neutral.chain (h : Neutral D t C γ β E) (hg : DifferentiableAt ℝ γ E)
    (hb : DifferentiableAt ℝ β E) :
    deriv γ E - deriv β E + dc D t C E * deriv C E = 0 := by
  let G := fderiv ℝ D (t E,C E,E)
  have hs : G (1,0,0) = 0 := h.flat
  have hp : HasDerivAt (fun e => (t e,C e,e)) (deriv t E,deriv C E,1) E :=
    h.height.hasDerivAt.prodMk (h.fold.hasDerivAt.prodMk (hasDerivAt_id' E))
  have hq : HasDerivAt (fun e => (t E,C E,e)) (0,0,1) E :=
    (hasDerivAt_const E (t E)).prodMk ((hasDerivAt_const E (C E)).prodMk (hasDerivAt_id' E))
  have h₁ : HasDerivAt (fun _ : ℝ => (0:ℝ)) (G (deriv t E,deriv C E,1)) E :=
    (h.smooth.hasFDerivAt.comp_hasDerivAt E hp).congr_of_eventuallyEq
      (h.along.mono fun _ he => he.symm)
  have h₂ : HasDerivAt (γ - β) (G (0,0,1)) E :=
    (h.smooth.hasFDerivAt.comp_hasDerivAt E hq).congr_of_eventuallyEq
      (h.frozen.mono fun _ he => he.symm)
  have he : G (0,0,1) = deriv γ E - deriv β E :=
    h₂.unique (hg.hasDerivAt.sub hb.hasDerivAt)
  have hz : G (deriv t E,deriv C E,1) = 0 := h₁.unique (hasDerivAt_const _ _)
  have hv : (deriv t E,deriv C E,(1:ℝ)) =
      deriv t E • ((1,0,0) : Point) + deriv C E • ((0,1,0) : Point) + (0,0,1) := by
    ext <;> simp
  rw [hv,map_add,map_add,map_smul,map_smul,hs,smul_zero,zero_add,he,smul_eq_mul] at hz
  change deriv γ E - deriv β E + G (0,1,0) * deriv C E = 0
  linarith only [hz]

end Rotor.Turn
end
