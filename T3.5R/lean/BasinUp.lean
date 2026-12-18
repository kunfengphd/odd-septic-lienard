import DFamily

/-! An upper ray for the physical right-half return map.
The domain can exclude a nontrivial interval near zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {u s t : ℝ}

theorem alpha_atTop (h : coeff μ) (hc : 0 ≤ μ.c) (ht : live μ t) :
    Tendsto (α μ) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨D,hD,hfar⟩ := h.cSweep.far B
  filter_upwards [eventually_gt_atTop t,eventually_ge_atTop (D^2/2)] with p hp hp'
  have he := ht.higher hp
  have hd : D ≤ Real.sqrt (2*p) := (Real.le_sqrt (by linarith) (by nlinarith)).mpr
    (by linarith)
  have inc : force (OddRotate.vary μ 0) (Real.sqrt (2*p)) ≤ force μ (Real.sqrt (2*p)) :=
    h.cSweep.inc _ _ hc _ (hD.trans_le hd)
  exact (show B ≤ Real.sqrt (2*p)+B from le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
    ((hfar _ hd).le.trans (inc.trans (peak_upper he)))

theorem starts_mono (h : coeff μ) (hc : 0 ≤ μ.c) (hu : u ∈ starts μ) (hs : u ≤ s) :
    s ∈ starts μ := by
  rw [starts_eq_range] at hu ⊢
  obtain ⟨t,ht,rfl⟩ := hu
  change live μ t at ht
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop t).and
    ((alpha_atTop h hc ht).eventually_ge_atTop s)).exists
  have hl : ∀ i ∈ Icc t b, live μ i := by
    intro i hi
    rcases hi.1.eq_or_lt with rfl | e
    · exact ht
    exact ht.higher e
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hb
    (show ContinuousOn (α μ) (Icc t b) from fun j hj =>
      (hl j hj).α_analytic.continuousAt.continuousWithinAt)
    (show s ∈ Icc (α μ t) (α μ b) from ⟨hs,hb'⟩)
  exact ⟨z,hl z hz,he⟩

theorem starts_up (h : coeff μ) (hc : 0 < μ.c) (hu : u ∈ starts μ) (hs : u < s) :
    s ∈ starts μ := starts_mono h hc.le hu hs.le

end Rotor.DGlobal
end
