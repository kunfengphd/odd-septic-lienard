import BasinUpPaths
import BasinUpPlane

/-! The two sets in the sign test are precisely the two connected
components of the complement of the cycle. The proof uses the explicit
horizontal and vertical paths, independently of the Jordan curve theorem. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {Γ : Set (ℝ × ℝ)} {p : ℝ} {g : ℝ → ℝ} {F : ℝ × ℝ → ℝ}

structure PlaneComponents (Γ : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) : Prop where
  innerPath : IsPathConnected {z | F z < 0}
  outerPath : IsPathConnected {z | 0 < F z}
  inner : ∀ z, F z < 0 → connectedComponentIn Γᶜ z = {w | F w < 0}
  outer : ∀ z, 0 < F z → connectedComponentIn Γᶜ z = {w | 0 < F w}
  unbounded : ∀ R : ℝ, ∃ z, 0 < F z ∧ R < ‖z‖

theorem negative_component (hc : Continuous F) (wall : ∀ z, F z = 0 ↔ z ∈ Γ)
    (hp : IsPathConnected {z | F z < 0}) (z) (hz : F z < 0) :
    connectedComponentIn Γᶜ z = {w | F w < 0} := by
  have sub : {w | F w < 0} ⊆ Γᶜ := fun w hw h => (show F w < 0 from hw).ne ((wall w).mpr h)
  apply Subset.antisymm _ (hp.isConnected.isPreconnected.subset_connectedComponentIn hz sub)
  intro w hw
  change F w < 0
  by_contra! h
  obtain ⟨v,hv,hz'⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn (sub hz)) hw hc.continuousOn
    (show 0 ∈ Icc (F z) (F w) from ⟨hz.le,h⟩)
  exact connectedComponentIn_subset _ _ hv ((wall v).mp hz')

theorem Barrier.components (br : Barrier μ p Γ g) : PlaneComponents Γ (planeScore p g) := by
  let F := planeScore p g
  have hc := plane_cont p br.cont
  refine ⟨br.inside_path,br.outside_path,negative_component hc br.wall br.inside_path,?_,?_⟩
  · intro z hz
    have wall : ∀ z, -F z = 0 ↔ z ∈ Γ := by
      intro v
      rw [neg_eq_zero]
      exact br.wall v
    have hp : IsPathConnected {v | -F v < 0} := by
      simpa only [neg_neg_iff_pos] using (show IsPathConnected {v | 0 < F v} from br.outside_path)
    simpa only [neg_neg_iff_pos] using negative_component (F := fun v => -F v)
      hc.neg wall hp z (neg_neg_of_pos hz)
  intro R
  refine ⟨(|R|+1,p+1),br.above _,?_⟩
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact (show R < |(|R|+1)| by linarith [le_abs_self (|R|+1),le_abs_self R]).trans_le
    (le_max_left _ _)

theorem plane_separation (h : coeff μ) (hc : 0 ≤ μ.c) (hp : p ∈ returnZeros μ) :
    ∃ Γ F, PlaneDomain μ p Γ F ∧ PlaneComponents Γ F := by
  obtain ⟨Γ,g,br⟩ := exists_barrier hp
  exact ⟨Γ,_,br.domain h hc,br.components⟩

end Rotor.DGlobal
end
