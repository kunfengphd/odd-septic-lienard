import BasinInvariant

/-! Transfer the geometric sign of an initial right-half-plane state
to the radius of the first crossing. A solution avoiding the axis
approaches the origin and must start inside the barrier. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {x y : ℝ → ℝ} {p s : ℝ} {Γ : Set (ℝ × ℝ)} {g : ℝ → ℝ}

theorem right_until_entry (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hx : 0 ≤ x 0) (hn : ∀ i ∈ Ico 0 s, x i ≠ 0) :
    ∀ i ∈ Icc 0 s, 0 ≤ x i := by
  intro i hi
  by_contra! hneg
  have hc : ContinuousOn x (Icc 0 i) := fun _ hj =>
    (ode _ hj.1).dx.continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hi.1 hc
    (show (0:ℝ) ∈ Icc (x i) (x 0) from ⟨hneg.le,hx⟩)
  have hti := ht.2.lt_of_ne (fun eq => hneg.ne (eq ▸ he))
  exact hn t ⟨ht.1,hti.trans_le hi.2⟩ he

theorem Barrier.transfer (br : Barrier μ p Γ g) (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : 0 ≤ x 0) :
    (x 0 ^ 2 / 2 < g (y 0) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ∨
    ∃ s ≥ 0, x s = 0 ∧ 0 < |y s| ∧
      (x 0 ^ 2 / 2 < g (y 0) ↔ |y s| < p) ∧ (g (y 0) < x 0 ^ 2 / 2 ↔ p < |y s|) := by
  have hg : 0 < g 0 := (br.inside 0).mpr (by simpa using br.radius)
  by_cases he : (x 0,y 0) = (0,0)
  · obtain ⟨hx₀,hy₀⟩ := Prod.mk.inj he
    have hz := equilibrium ode hx₀ hy₀
    left
    exact ⟨by simpa [hx₀,hy₀] using hg,
      tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ hi => (hz _ hi).1.symm),
      tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ hi => (hz _ hi).2.symm)⟩
  by_cases hh : ∃ i ≥ 0, x i = 0
  · obtain ⟨i,hi,hxi⟩ := hh
    have c : ContinuousOn x (Icc 0 i) :=
      fun _ hj => (ode _ hj.1).dx.continuousAt.continuousWithinAt
    have compact : IsCompact (Icc 0 i ∩ x ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s,hs,hmin⟩ := compact.exists_isLeast ⟨i,⟨hi,le_rfl⟩,hxi⟩
    have hfirst (t : ℝ) (ht : t ∈ Ico 0 s) : x t ≠ 0 :=
      fun hz => ht.2.not_ge (hmin (show t ∈ Icc 0 i ∩ x ⁻¹' {0} from
        ⟨⟨ht.1,ht.2.le.trans hs.1.2⟩,hz⟩))
    have hxs : x s = 0 := hs.2
    have hh := br.side ode hs.1.1 (right_until_entry ode hx hfirst)
    refine Or.inr ⟨s,hs.1.1,hxs,axis_transverse ode hs.1.1 hxs he,?_⟩
    simpa only [hxs,zero_pow (by decide : 2 ≠ 0),zero_div,br.inside,br.outside] using hh
  have hn : ∀ i ≥ 0, x i ≠ 0 := fun i hi hz => hh ⟨i,hi,hz⟩
  obtain ⟨tx,ty⟩ := avoids_axis h hc ode hn
  have hv : Tendsto (fun t => x t ^ 2 / 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div] using (tx.pow 2).div_const 2
  have hw : Tendsto (fun t => g (y t)) atTop (𝓝 (g 0)) := (br.cont.tendsto _).comp ty
  obtain ⟨s,hs,hlt⟩ := ((eventually_ge_atTop (0:ℝ)).and (hv.eventually_lt hw hg)).exists
  exact Or.inl ⟨(br.side ode hs (right_until_entry ode hx (fun _ hj => hn _ hj.1))).1.mpr hlt,
    tx,ty⟩

end Rotor.DGlobal
