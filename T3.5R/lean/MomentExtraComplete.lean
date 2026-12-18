import MomentExtraTheorem
import MomentExtraMeasure

/-! Section 5, including probability laws with support exactly
[0, 2t] and both strictly increasing sequences of lower bounds. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit DGlobal

theorem section_five_complete {μ : Model} (h : coeff μ) {c : ℝ}
    (hf : Fold (OddRotate.vary μ) c) :
    let M := OddRotate.vary μ c
    ∃ t, critical M t ∧
      (∃ ν, MMoment.Represents (2*t) (rawMoments M t) ν) ∧
      (∃ η, MMoment.Represents (2*t) (moments M t) η) ∧
      MMoment.BothBounds (2*t) (rawMoments M t) (moments M t) ∧
      (∀ j, ∃ C U, Germ M t j C U) ∧
      (∀ j C U, Germ M t j C U →
        rawMoments M t j = -deriv C 0 ∧ moments M t j = -deriv C 0 / (2*(j:ℝ)+1)) := by
  obtain ⟨t,ht,hb,he,hd⟩ := section_five h hf
  obtain ⟨ν,hν⟩ := (full_arc ht.1).law
  exact ⟨t,ht,⟨ν,hν⟩,hν.normalized,hb,he,hd⟩

end Rotor.MGrad
end
