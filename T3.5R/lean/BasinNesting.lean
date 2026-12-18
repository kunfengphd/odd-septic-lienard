import BasinCurve
import BasinUpGeometry

/-! The section order gives strict nesting of the closed planar
regions, with a uniform separation in the outer defining function. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {p q : ℝ} {Γ Δ : Set (ℝ × ℝ)} {f g : ℝ → ℝ}

theorem Barrier.separate (a : Barrier μ p Γ f) (b : Barrier μ q Δ g) (hpq : p < q) :
    Disjoint Γ Δ := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have he := a.orbit.common b.orbit hz hz'
  have htop : (0,q) ∈ Γ := he.symm ▸ b.top
  have hq := (a.graph 0 le_rfl q).mp htop
  have hn := (a.outside q).mpr (by rwa [abs_of_pos b.radius])
  norm_num at hq
  exact hn.ne' hq

theorem Barrier.graph_lt (a : Barrier μ p Γ f) (b : Barrier μ q Δ g)
    (hpq : p < q) {y : ℝ} (hy : |y| ≤ p) : f y < g y := by
  have hp : f p < g p := by
    rw [(a.zero p).mpr (abs_of_pos a.radius)]
    exact (b.inside p).mpr (by rwa [abs_of_pos a.radius])
  by_contra! hn
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  obtain ⟨w,hw,hz⟩ := intermediate_value_Icc hr (b.cont.sub a.cont).continuousOn
    (show (0:ℝ) ∈ Icc ((g-f) y) ((g-f) p) from ⟨sub_nonpos.mpr hn,(sub_pos.mpr hp).le⟩)
  have hfg : g w = f w := sub_eq_zero.mp hz
  have hw' : |w| ≤ p := abs_le.mpr ⟨hl.trans hw.1,hw.2⟩
  have hv : 0 < f w := hfg ▸ (b.inside w).mpr (hw'.trans_lt hpq)
  let z := Real.sqrt (2*f w)
  have h₀ : 0 ≤ z := Real.sqrt_nonneg _
  have he : z^2/2 = f w := by
    unfold z
    rw [Real.sq_sqrt (by positivity)]
    ring
  exact Set.disjoint_left.mp (a.separate b hpq) ((a.graph _ h₀ w).mpr he)
    ((b.graph _ h₀ w).mpr (he.trans hfg.symm))

theorem Barrier.nested (a : Barrier μ p Γ f) (b : Barrier μ q Δ g)
    (hpq : p < q) (z : ℝ × ℝ) (h : planeScore p f z ≤ 0) : planeScore q g z < 0 := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (he : planeScore p f (x,y) ≤ 0) :
      planeScore q g (x,y) < 0 := by
    have hl : x^2/2 ≤ f y := le_of_not_gt fun h' => he.not_gt ((a.sign hx y).2.1.mpr h')
    have hy : |y| ≤ p := le_of_not_gt fun h' =>
      (((a.outside y).mpr h').not_ge ((show 0 ≤ x^2/2 by positivity).trans hl))
    exact (b.sign hx y).1.mpr (hl.trans_lt (a.graph_lt b hpq hy))
  rcases z with ⟨x,y⟩
  rcases le_total 0 x with hx|hx
  · exact aux _ _ hx h
  rw [← plane_reflect] at h ⊢
  exact aux _ _ (neg_nonneg.mpr hx) h

theorem Barrier.compact (a : Barrier μ p Γ f) :
    IsCompact {z | planeScore p f z ≤ 0} := by
  obtain ⟨R,_,hr⟩ := a.box
  refine (isCompact_closedBall (0:ℝ × ℝ) R).of_isClosed_subset
    (isClosed_le (plane_cont _ a.cont) continuous_const) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hr z hz).le

theorem Barrier.uniform_inside (a : Barrier μ p Γ f) (b : Barrier μ q Δ g)
    (hpq : p < q) : ∃ δ > 0, ∀ z, planeScore p f z ≤ 0 → planeScore q g z ≤ -δ := by
  obtain ⟨z,hz,hm⟩ := a.compact.exists_isMaxOn ⟨(0,0),a.origin.le⟩
    (plane_cont q b.cont).continuousOn
  refine ⟨-planeScore q g z,neg_pos.mpr (a.nested b hpq z hz),fun w hw => ?_⟩
  rw [neg_neg]
  exact hm hw

end Rotor.DGlobal
