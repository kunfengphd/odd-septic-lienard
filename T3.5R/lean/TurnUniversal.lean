import TurnCompare
import Mathlib.Topology.MetricSpace.Cauchy

/-! Universality by direct Cauchy comparison on expanding intervals.
The estimates compare arbitrary pairs, even when they come from
different physical profiles with different bounds and curvatures. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

structure Family where
  V : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  radius : ℝ → ℝ
  B : ℝ
  grow : Tendsto radius atTop atTop
  arc : ∀ᶠ E in atTop, Arc (V E) (G E) (P E) (radius E) B
  approx : ∀ R > 0, ∀ δ > 0, ∀ᶠ E in atTop, Close (G E) R δ

namespace Family

def value (F : Family) (E : ℝ) := excess (F.V E) (F.P E) (F.radius E)

theorem Bpos (F : Family) : 0 < F.B := by
  obtain ⟨_,h⟩ := F.arc.exists
  exact h.Bpos

theorem pair (F H : Family) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, dist (F.value i) (H.value j) < ε := by
  let R := 12*(F.B+H.B)/ε
  let δ := ε/(24*R)
  have h₁ := F.Bpos
  have h₂ := H.Bpos
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : 3*(F.B+H.B)/R + 6*R*δ < ε := by
    rw [show 3*(F.B+H.B)/R = ε/4 by unfold R; field_simp; ring,
      show 6*R*δ = ε/4 by unfold δ; field_simp; ring]
    linarith
  have hb : 3*F.B/R + 6*R*δ < ε := by
    exact (add_le_add (div_le_div_of_nonneg_right
      (by linarith only [h₂] : 3*F.B ≤ 3*(F.B+H.B)) hR.le) le_rfl).trans_lt hc
  have hd : 3*H.B/R + 6*R*δ < ε := by
    exact (add_le_add (div_le_div_of_nonneg_right
      (by linarith only [h₁] : 3*H.B ≤ 3*(F.B+H.B)) hR.le) le_rfl).trans_lt hc
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (F.arc.and ((F.grow.eventually (eventually_gt_atTop R)).and (F.approx R hR δ hδ)))
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (H.arc.and ((H.grow.eventually (eventually_gt_atTop R)).and (H.approx R hR δ hδ)))
  refine ⟨max m n,fun i hi j hj => ?_⟩
  obtain ⟨hf,hr,hg⟩ := hm i (le_of_max_le_left hi)
  obtain ⟨hh,hs,hk⟩ := hn j (le_of_max_le_right hj)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by unfold value; linarith only [(hh.compare hf hR hs hr hδ.le hk hg).trans_lt hd],
    (hf.compare hh hR hr hs hδ.le hg hk).trans_lt hb⟩

theorem limit (F : Family) : ∃ L > 0, Tendsto F.value atTop (𝓝 L) := by
  have h : CauchySeq F.value := Metric.cauchySeq_iff.mpr (F.pair F)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete h
  have hb := F.Bpos
  refine ⟨L,(show 0 < 1/(2*F.B) by positivity).trans_le ?_,hL⟩
  apply ge_of_tendsto hL
  filter_upwards [F.arc] with E hE using hE.lower hE.rpos.le le_rfl

theorem same (F H : Family) {L : ℝ} (h : Tendsto F.value atTop (𝓝 L)) :
    Tendsto H.value atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := H.pair F _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N,Metric.tendsto_nhds.1 h _ (half_pos hε)] with E hE ht
  exact (dist_triangle _ (F.value E) _).trans_lt
    ((add_lt_add (hN E hE E hE) ht).trans_eq (add_halves ε))

end Family

theorem universal : ∃ L > 0, ∀ F : Family, Tendsto F.value atTop (𝓝 L) := by
  by_cases h : Nonempty Family
  · obtain ⟨F⟩ := h
    obtain ⟨L,hL,ht⟩ := F.limit
    exact ⟨L,hL,fun H => F.same H ht⟩
  exact ⟨1,zero_lt_one,fun F => (h ⟨F⟩).elim⟩

end Rotor.Turn
end
