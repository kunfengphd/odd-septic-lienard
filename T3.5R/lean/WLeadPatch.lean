import MScale

/-! The ray with third root t=-1 gives active, arbitrarily small
coefficient pairs at every fixed positive damping strength. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.Joint
open OddOrbit OddSharp OddRotate DGlobal

theorem patch (μ : Model) (hμ : μ.tail = [(3,1)]) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α ∧ μ.ε * M (-7*α/8) (-35*α^2/48) ^ 3 < δ ∧
      ∃ c, Fold (vary (adjust μ (-7*α/8) (-35*α^2/48) 0)) c := by
  obtain ⟨R,_,hr⟩ := Drift.Seventh.physicalC (-1) (by norm_num)
  have hm : Continuous (fun α : ℝ => μ.ε * M (-7*α/8) (-35*α^2/48) ^ 3) := by
    unfold M; fun_prop
  have hs := hm.continuousAt (x := 0) |>.eventually
    (eventually_lt_nhds (by simpa [M] using hd :
      μ.ε * M (-7*(0:ℝ)/8) (-35*(0:ℝ)^2/48) ^ 3 < δ))
  have ht : Tendsto (fun α => μ.ε*α^3) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Continuous (fun α : ℝ => μ.ε*α^3) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with α hα using mul_pos μ.positive (pow_pos hα _)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hs,ht.eventually hr] with α hα hsmall hfold
  have h := (hfold μ hμ α hα rfl).fold
  rw [show α * Drift.Seventh.a (-1) = -7*α/8 by unfold Drift.Seventh.a; ring,
      show α^2 * Drift.Seventh.b (-1) = -35*α^2/48 by unfold Drift.Seventh.b; ring] at h
  exact ⟨hα,hsmall,_,h⟩

theorem patch_exists (μ : Model) (hμ : μ.tail = [(3,1)]) {δ : ℝ} (hd : 0 < δ)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (0,0)) :
    ∃ a b, (a,b) ∈ U ∧ a < 0 ∧ b < 0 ∧ μ.ε * M a b ^ 3 < δ ∧
      ∃ c, Fold (vary (adjust μ a b 0)) c := by
  have ht : Tendsto (fun α => (-7*α/8,-35*α^2/48)) (𝓝[>] (0:ℝ)) (𝓝 (0,0)) := by
    simpa using (show Continuous (fun α : ℝ => (-7*α/8,-35*α^2/48))
      by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨α,⟨hα,hs,hf⟩,hu⟩ := ((patch μ hμ hd).and
    (ht.eventually (eventually_mem_set.mpr hU))).exists
  exact ⟨-7*α/8,-35*α^2/48,hu,by linarith,by nlinarith [pow_pos hα 2],hs,hf⟩

end Rotor.Joint
end
