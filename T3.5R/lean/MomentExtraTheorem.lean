import D2Moments
import MomentExtraLimit

/-! Both moment bounds for every positive fold of the physical system.
The primitive coefficient derivative is the raw moment. All monomial
directions are taken via the unique local analytic fold continuation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit DGlobal

variable {μ : Model} {t : ℝ}

def rawMoments (μ : Model) (t : ℝ) :=
  MMoment.raw (L μ t) (R μ t) (weight μ t) (Z μ t)

theorem full_arc (hp : live μ t) :
    MMoment.FullArc (L μ t) (R μ t) (2*t) (weight μ t) (Z μ t) := by
  have h := hp.excursion
  refine ⟨arc hp,?_,0,⟨h.left,h.right⟩,?_⟩
  · simp [Z,h.start]
  unfold Z
  linarith only [h.peak]

theorem both_at_height (hp : live μ t) :
    MMoment.BothBounds (2*t) (rawMoments μ t) (moments μ t) :=
  (full_arc hp).both

theorem section_five (h : coeff μ) {c : ℝ} (hf : Fold (OddRotate.vary μ) c) :
    let M := OddRotate.vary μ c
    ∃ t, critical M t ∧ MMoment.BothBounds (2*t) (rawMoments M t) (moments M t) ∧
      (∀ j, ∃ C U, Germ M t j C U) ∧
      (∀ j C U, Germ M t j C U →
        rawMoments M t j = -deriv C 0 ∧ moments M t j = -deriv C 0 / (2*(j:ℝ)+1)) := by
  obtain ⟨t,ht,_,he,hd⟩ := appendix_D2 h hf
  refine ⟨t,ht,both_at_height ht.1,he,?_⟩
  intro j C U hg
  have hv := hd j C U hg
  refine ⟨?_,hv⟩
  have hn : 2*(j:ℝ)+1 ≠ 0 := by positivity
  exact mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp hv)

end Rotor.MGrad
end
