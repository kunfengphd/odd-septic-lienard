import MGradHeight
import MGradBeam

/-! The physical gradient is a sequence of moments with a single,
continuous, strictly positive interior weight. The extra factor 2j+1
belongs to the normalization of the gradient, not to this weight. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit

variable {μ : Model} {t : ℝ}

theorem beam_integral (hp : live μ t) (hstat : deriv (E μ) t = 0) (j : ℕ) :
    deriv (fun w => VarFlow.energy (VarFlow.beam μ.tail j) ((w,knobs μ),t)) 0 =
      ∫ s in L μ t..R μ t, weight μ t s * Z μ t s ^ j := by
  rw [(beam_derivative hp j).deriv]
  exact stationary_integral hp hstat ((beam_family hp j).law hp)

end Rotor.MGrad
end
