import BasinUpLimit

/-! The nonempty half-return domain is an open ray. A positive left
endpoint does not itself correspond to a returning trajectory. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ}

theorem starts_ray (h : coeff μ) (hc : 0 ≤ μ.c) (hne : (starts μ).Nonempty) :
    0 ≤ sInf (starts μ) ∧ starts μ = Ioi (sInf (starts μ)) := by
  have positive : ∀ u ∈ starts μ, 0 ≤ u := fun _ hu =>
    (right_next.mpr ⟨hu,rfl⟩).top.le
  have bounded : BddBelow (starts μ) := ⟨0,fun _ hu => positive _ hu⟩
  refine ⟨le_csInf hne positive,?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (starts_open μ) u hu
    have hw : u-ε/2 ∈ starts μ := by
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact (csInf_le bounded hw).trans_lt (by linarith)
  intro hu
  obtain ⟨v,hv,vu⟩ := exists_lt_of_csInf_lt hne (show sInf (starts μ) < u from hu)
  exact starts_mono h hc hv vu.le

theorem edge_decays (h : coeff μ) (hc : 0 ≤ μ.c) (hne : (starts μ).Nonempty)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0)
    (hy : 0 < y 0) (edge : y 0 ≤ sInf (starts μ)) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  apply no_start_zero h hc ode hx hy
  rw [(starts_ray h hc hne).2]
  exact not_lt.mpr edge

end Rotor.DGlobal
end
