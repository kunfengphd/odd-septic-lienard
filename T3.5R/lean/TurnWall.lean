import OddPhase
import OddGain

/-! Strong-damping wall directly on the physical ordinate graph.
The shifted energy H(y)+(y-k)^2/2 has derivative φ(H(y))-k. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn
open OddOrbit

variable {μ : Model} {H : ℝ → ℝ} {l r z t U V : ℝ}

def shifted (H : ℝ → ℝ) (k y : ℝ) := H y + (y-k)^2/2

theorem graph_wall (G : ClosedGraph μ H l r) (J : Peak μ H l r z)
    (hu : IsGreatest (phi μ '' Icc 0 (H z)) U)
    (hv : IsLeast (phi μ '' Icc 0 (H z)) V) :
    0 ≤ r-U ∧ r-U ≤ Real.sqrt (2*H z) ∧
    0 ≤ V-l ∧ V-l ≤ Real.sqrt (2*H z) := by
  have hh (y : ℝ) (hy : y ∈ Ioo l r) : H y ∈ Icc 0 (H z) := by
    refine ⟨(G.interior y hy).1.le,?_⟩
    by_cases he : y = z
    · exact he ▸ le_rfl
    exact (J.maximum y (Ioo_subset_Icc_self hy) he).le
  have hi (p : ℝ) (hp : p ∈ Icc 0 (H z)) : phi μ p ∈ Icc l r := by
    have hc : IsClosed {x : ℝ | phi μ x ∈ Icc l r} :=
      isClosed_Icc.preimage (OddGain.phi_cont μ)
    have hs : Ioo 0 (H z) ⊆ {x : ℝ | phi μ x ∈ Icc l r} := by
      intro x hx
      obtain ⟨a,⟨ha,he⟩,_⟩ := J.lowerHit x hx
      obtain ⟨b,⟨hb,hf⟩,_⟩ := J.upperHit x hx
      exact ⟨by rw [← he]; exact (ha.1.trans (J.lowerSign a ha).2).le,
        by rw [← hf]; exact ((J.upperSign b hb).2.trans hb.2).le⟩
    have hs' := closure_minimal hs hc
    rw [closure_Ioo J.positive.ne] at hs'
    exact hs' hp
  have hm : phi μ '' Icc 0 (H z) ⊆ Icc l r := by
    rintro _ ⟨p,hp,rfl⟩
    exact hi p hp
  have hU := hm hu.1
  have hV := hm hv.1
  have hc (k : ℝ) : ContinuousOn (shifted H k) (Icc l r) :=
    G.cont.add (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2)
  have hd (k y : ℝ) (hy : y ∈ Ioo l r) :
      HasDerivAt (shifted H k) (phi μ (H y)-k) y := by
    convert! (G.interior y hy).2.add
      ((((hasDerivAt_id' y).sub_const k).pow 2).div_const 2) using 1
    norm_num
  have hu' : AntitoneOn (shifted H U) (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r) (hc U)
    · rw [interior_Icc]
      exact fun y hy => (hd U y hy).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    rw [(hd U y hy).deriv]
    exact sub_nonpos.mpr (hu.2 (mem_image_of_mem _ (hh y hy)))
  have hv' : MonotoneOn (shifted H V) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) (hc V)
    · rw [interior_Icc]
      exact fun y hy => (hd V y hy).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    rw [(hd V y hy).deriv]
    exact sub_nonneg.mpr (hv.2 (mem_image_of_mem _ (hh y hy)))
  have ht (y : ℝ) (hy : y ∈ Icc l r) : H y ≤ H z := by
    by_cases he : y = z
    · exact he ▸ le_rfl
    exact (J.maximum y hy he).le
  have h₁ := hu' hU (right_mem_Icc.mpr G.ordered.le) hU.2
  have h₂ := hv' (left_mem_Icc.mpr G.ordered.le) hV hV.1
  simp only [shifted,G.lower,G.upper,sub_self] at h₁ h₂
  refine ⟨sub_nonneg.mpr hU.2,Real.le_sqrt_of_sq_le ?_,
    sub_nonneg.mpr hV.1,Real.le_sqrt_of_sq_le ?_⟩
  · linarith only [h₁,ht U hU]
  linarith only [h₂,ht V hV]

theorem wall (hp : live μ t) (hu : IsGreatest (phi μ '' Icc 0 t) U)
    (hv : IsLeast (phi μ '' Icc 0 t) V) :
    0 ≤ A μ 0 t - U ∧ A μ 0 t - U ≤ Real.sqrt (2*t) ∧
    0 ≤ B μ 0 t + V ∧ B μ 0 t + V ≤ Real.sqrt (2*t) := by
  have g := hp.moving.family
  have h := graph_wall (U := U) (V := V) g.graph g.peak
  simp only [height_at_peak hp.excursion] at h
  specialize h hu hv
  obtain ⟨ha,hb⟩ := hp.excursion.at_axis
  unfold A B distanceA distanceB
  rw [ha,hb,phi_zero,zero_sub,sub_zero,show -Yp μ (R μ t) t + V = V - Yp μ (R μ t) t by ring]
  exact h

theorem wall_exists (hp : live μ t) :
    ∃ U V, IsGreatest (phi μ '' Icc 0 t) U ∧ IsLeast (phi μ '' Icc 0 t) V ∧
    0 ≤ A μ 0 t - U ∧ A μ 0 t - U ≤ Real.sqrt (2*t) ∧
    0 ≤ B μ 0 t + V ∧ B μ 0 t + V ≤ Real.sqrt (2*t) := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := t)).image (OddGain.phi_cont μ)
  have hn := (nonempty_Icc.mpr hp.hits.1.le).image (phi μ)
  obtain ⟨U,hu⟩ := hc.exists_isGreatest hn
  obtain ⟨V,hv⟩ := hc.exists_isLeast hn
  exact ⟨U,V,hu,hv,wall hp hu hv⟩

end Rotor.Turn
end
