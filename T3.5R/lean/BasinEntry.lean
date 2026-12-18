import BasinUpHit

/-! From arbitrary initial position to the physical section. A trajectory
which stays in an open half-plane tends to the origin. If it meets the
axis, its first crossing is transverse except at the equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {x y : ℝ → ℝ} {s : ℝ}

theorem half_plane_zero (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : ∀ i > 0, 0 < x i) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨X,Y,hX,hY⟩ := right_limits h hc ode hx
  have ex : X = 0 := neg_eq_zero.mp
    (derivative_limit_zero (fun t ht => (ode t ht).dy) hY hX.neg)
  have ey := derivative_limit_zero (fun t ht => (ode t ht).dx) hX
    (hY.sub (((force_smooth μ).continuous.tendsto X).comp hX))
  rw [ex,force_zero,sub_zero] at ey
  exact ⟨ex ▸ hX,ey ▸ hY⟩

theorem avoids_axis (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hn : ∀ i ≥ 0, x i ≠ 0) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  have c (i : ℝ) : ContinuousOn x (Icc 0 i) := fun j hj =>
    (ode j hj.1).dx.continuousAt.continuousWithinAt
  rcases (hn _ le_rfl).lt_or_gt with neg|pos
  · have ht (i : ℝ) (hi : 0 < i) : 0 < -x i := by
      by_contra! he
      obtain ⟨t,ht,hx⟩ := intermediate_value_Icc hi.le (c i)
        (show (0:ℝ) ∈ Icc (x 0) (x i) from ⟨neg.le,neg_nonpos.mp he⟩)
      exact hn t ht.1 hx
    obtain ⟨hx,hy⟩ := half_plane_zero h hc (fun i hi => (ode i hi).central) ht
    exact ⟨by simpa only [neg_neg,neg_zero] using hx.neg,
      by simpa only [neg_neg,neg_zero] using hy.neg⟩
  apply half_plane_zero h hc ode
  intro i hi
  by_contra! he
  obtain ⟨t,ht,hx⟩ := intermediate_value_Icc' hi.le (c i)
    (show (0:ℝ) ∈ Icc (x i) (x 0) from ⟨he,pos.le⟩)
  exact hn t ht.1 hx

theorem zero_orbit (μ : Model) (i : ℝ) :
    SolvesAt μ (fun _ => 0) (fun _ => 0) i := by
  constructor <;> simp [force_zero,hasDerivAt_const]

theorem equilibrium (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0) (hy : y 0 = 0) :
    ∀ i ≥ 0, x i = 0 ∧ y i = 0 := by
  intro i hi
  have hh := odd_unique (μ := μ) (t := i) (fun j hj => ode j hj.1)
    (fun j _ => zero_orbit μ j) hx hy (right_mem_Icc.mpr hi)
  exact Prod.mk.inj hh

theorem axis_transverse (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hs : 0 ≤ s)
    (hx : x s = 0) (hne : (x 0,y 0) ≠ (0,0)) : 0 < |y s| := by
  apply abs_pos.mpr
  intro hy
  let F := -(field μ)
  have q₁ : Shift.Path F 0 (fun i => (x (s-i),y (s-i))) (0,0) s := by
    refine ⟨by simp [hx,hy],?_⟩
    intro i hi
    have hi' := ode (s-i) (sub_nonneg.mpr hi.2)
    have hh := hi'.vector.scomp i ((hasDerivAt_id' i).const_sub s)
    simpa only [Shift.Law,F,Pi.zero_apply,add_zero,Pi.neg_apply,Function.comp_def,
      neg_one_smul] using hh
  have q₂ : Shift.Path F 0 (fun _ => (0,0)) (0,0) s := by
    refine ⟨rfl,?_⟩
    intro i _
    simp [Shift.Law,F,field,force_zero]
    exact hasDerivAt_const i ((0,0) : ℝ × ℝ)
  have he := Shift.Path.unique (field_C1 μ).neg (show Continuous (0 : ℝ → ℝ × ℝ)
    from continuous_const) q₁ q₂ (right_mem_Icc.mpr hs)
  exact hne (by simpa only [sub_self] using he)

theorem first_axis (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) :
    (Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ∨
    ∃ s ≥ 0, x s = 0 ∧ 0 < |y s| ∧ ∀ t ∈ Ico 0 s, x t ≠ 0 := by
  by_cases he : (x 0,y 0) = (0,0)
  · have hz := equilibrium ode (Prod.mk.inj he).1 (Prod.mk.inj he).2
    left
    exact ⟨tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono
      fun _ hi => (hz _ hi).1.symm),tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono
      fun _ hi => (hz _ hi).2.symm)⟩
  by_cases hh : ∃ i ≥ 0, x i = 0
  · obtain ⟨i,hi,hx⟩ := hh
    have c : ContinuousOn x (Icc 0 i) :=
      fun _ hj => (ode _ hj.1).dx.continuousAt.continuousWithinAt
    have compact : IsCompact (Icc 0 i ∩ x ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s,hs,hmin⟩ := compact.exists_isLeast ⟨i,⟨hi,le_rfl⟩,hx⟩
    refine Or.inr ⟨s,hs.1.1,hs.2,axis_transverse ode hs.1.1 hs.2 he,?_⟩
    intro t ht hz
    exact ht.2.not_ge (hmin (show t ∈ Icc 0 i ∩ x ⁻¹' {0} from
      ⟨⟨ht.1,ht.2.le.trans hs.1.2⟩,hz⟩))
  exact Or.inl (avoids_axis h hc ode fun i hi hz => hh ⟨i,hi,hz⟩)

end Rotor.DGlobal
