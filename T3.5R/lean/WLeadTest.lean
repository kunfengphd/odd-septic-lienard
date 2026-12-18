import WLeadStationary

/-! Positivity test for the compact chart. At the endpoint p=1 the
averaged intercept vanishes. A short line segment of decreasing cubic
coefficients has a positive value at its far end. The segment is
chosen once for a whole neighbourhood of the chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint
open WLead

variable {B Z : Arg → ℝ} {A : Coeff → ℝ} {R : Arg → ℝ} {p : ℝ}

def lowerB (y : Arg) (t : ℝ) : Arg := (y.1,y.2.1,y.2.2.1,y.2.2.2 - t)

theorem lowerB_zero (y : Arg) : lowerB y 0 = y := by simp [lowerB]

theorem endpoint_positive {δ c z : ℝ} (hδ : 0 < δ) (hz : 1/2 < z)
    (h : AtFold (lowerB (0,origin 1) δ) c z) : 0 < c := by
  obtain ⟨he,hs⟩ := AtFold.averaged (w := 1) (a := Drift.Compact.a 1)
    (b := Drift.Compact.b 1 - δ) h (by linarith)
  unfold cubic Drift.Compact.a Drift.Compact.b at he
  unfold Drift.Compact.a Drift.Compact.b at hs
  have hf : 0 < (z-1)*(3*z-1) := by nlinarith only [hs,hδ]
  have h1 : 0 < z-1 := pos_of_mul_pos_left hf (by linarith)
  have hc : c = 35/32*(z-1)*z^2 := by linear_combination he - z*hs
  have hz' : 0 < z := by linarith
  rw [hc]
  positivity

private def Regular (B Z : Arg → ℝ) (y : Arg) : Prop :=
  0 < y.2.2.2 ∧ 1/2 < Z y ∧ ContinuousAt B y ∧ AtFold y (B y) (Z y) ∧
    Stationary y.2.1 y.1 y.2.2.1 y.2.2.2 (B y) (Z y)

private theorem Germ.regular_segment (g : Germ (origin 1) (Drift.Compact.c 1) 1 B Z A R) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 ((0,origin 1) : Arg),
      0 < B (lowerB y δ) ∧ ∀ t ∈ Icc 0 δ, Regular B Z (lowerB y t) := by
  let r : Arg := (0,origin 1)
  have hb : 0 < r.2.2.2 := by norm_num [r,origin,Drift.Compact.b]
  have hz : 1/2 < Z r := by rw [show Z r = 1 from g.peak]; norm_num
  have hg : ∀ᶠ y in 𝓝 r, Regular B Z y := by
    have hh : ContinuousAt (fun y : Arg => y.2.2.2) r := by fun_prop
    filter_upwards [hh.eventually (eventually_gt_nhds hb),
      g.height.continuousAt.eventually (eventually_gt_nhds hz),
      g.smooth.eventually_analyticAt,g.solution,g.stationary zero_lt_one]
      with y hy hZ hB hq hs using ⟨hy,hZ,hB.continuousAt,hq,hs⟩
  have hi : Tendsto (fun x : Arg × ℝ => lowerB x.1 x.2)
      (𝓝 (r,0)) (𝓝 r) := by
    have hc : Continuous (fun x : Arg × ℝ => lowerB x.1 x.2) := by unfold lowerB; fun_prop
    simpa only [lowerB_zero] using hc.tendsto (r,0)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hi.eventually hg)
  obtain ⟨l,u,hu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨δ,hδ,hδu⟩ := exists_between hu.2
  have hs (y : Arg) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc 0 δ) : Regular B Z (lowerB y t) :=
    hUV (show (y,t) ∈ U ×ˢ V from ⟨hy,hsub ⟨hu.1.trans_le ht.1,ht.2.trans_lt hδu⟩⟩)
  have hd := hs r (mem_of_mem_nhds hU) δ (right_mem_Icc.mpr hδ.le)
  have hp := endpoint_positive hδ hd.2.1 hd.2.2.2.1
  have hc : ContinuousAt (fun y => B (lowerB y δ)) r :=
    hd.2.2.1.comp (f := fun y => lowerB y δ) (by unfold lowerB; fun_prop)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc.eventually (eventually_gt_nhds hp),eventually_mem_set.mpr hU]
    with y hy he using ⟨hy,hs y he⟩

theorem Germ.test (g : Germ (origin p) (Drift.Compact.c p) 1 B Z A R)
    (hp : p ∈ Icc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 ((0,origin p) : Arg), ∀ η w a b, y = (η,w,a,b) →
      0 < B y ∨ ∃ b' ∈ Ioc 0 b, ∃ z, Stationary w η a b' 0 z := by
  rcases hp.2.eq_or_lt with h|h
  · subst p
    obtain ⟨δ,hδ,hg⟩ := g.regular_segment
    filter_upwards [hg] with y hy
    intro η w a b he
    subst y
    by_cases hb : 0 < B (η,w,a,b)
    · exact Or.inl hb
    right
    let f := fun t => B (lowerB (η,w,a,b) t)
    have hf : ContinuousOn f (Icc 0 δ) := fun t ht =>
      ((hy.2 t ht).2.2.1.comp (f := lowerB (η,w,a,b)) (by unfold lowerB; fun_prop)).continuousWithinAt
    have h0 : f 0 ≤ 0 := by rw [show f 0 = B (η,w,a,b) by simp [f,lowerB_zero]]; exact le_of_not_gt hb
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hδ.le hf
      (show (0:ℝ) ∈ Icc (f 0) (f δ) from ⟨h0,hy.1.le⟩)
    have hi := hy.2 t ht
    refine ⟨b-t,⟨hi.1,sub_le_self _ ht.1⟩,Z (lowerB (η,w,a,b) t),?_⟩
    rw [← ht']
    exact hi.2.2.2.2
  · have hb : 0 < B (0,origin p) := by rw [g.base,Drift.Compact.c]; linarith
    filter_upwards [g.smooth.continuousAt.eventually (eventually_gt_nhds hb)]
      with y hy using fun _ _ _ _ _ => Or.inl hy

end Rotor.Joint
end
