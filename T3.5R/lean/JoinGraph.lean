import CaptureCompare

/-! A stopped reference flight admits a graph in the displacement
coordinate. The square of its speed is C¹ up to both stops. The proof
never divides by the speed, even at the endpoints. -/
open Set Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Join
open Trap

variable {b U : ℝ} {x v P g : ℝ → ℝ}

theorem lift_graph (hb : 0 < b) (hx : ContinuousOn x (Icc 0 b))
    (hv : ContinuousOn v (Icc 0 b)) (hm : StrictMonoOn x (Icc 0 b)) :
    ∃ P : ℝ → ℝ, Continuous P ∧ ∀ t ∈ Icc 0 b, P (x t) = v t := by
  have hl := left_mem_Icc.mpr hb.le
  have hr := right_mem_Icc.mpr hb.le
  have hlr := hm hl hr hb
  let S := Icc (x 0) (x b)
  have hit : ∀ y ∈ S, ∃ t ∈ Icc 0 b, x t = y :=
    fun _ hy => intermediate_value_Icc hb.le hx hy
  have im : MapsTo x (Icc 0 b) S := fun _ ht =>
    ⟨hm.monotoneOn hl ht ht.1,hm.monotoneOn ht hr ht.2⟩
  choose! j hj hj' using hit
  let F := v ∘ j
  have spec (t : ℝ) (ht : t ∈ Icc 0 b) : F (x t) = v t :=
    congrArg v (hm.injOn (hj _ (im ht)) ht (hj' _ (im ht)))
  have hF : ContinuousOn F S := by
    apply continuousOn_iff_isClosed.mpr
    intro T hT
    obtain ⟨W,hW,he⟩ := continuousOn_iff_isClosed.mp hv T hT
    have hc : IsCompact (Icc 0 b ∩ v ⁻¹' T) := by
      rw [inter_comm,he,inter_comm]
      exact isCompact_Icc.inter_right hW
    refine ⟨x '' (Icc 0 b ∩ v ⁻¹' T),(hc.image_of_continuousOn
      (hx.mono inter_subset_left)).isClosed,?_⟩
    ext y
    constructor
    · rintro ⟨hy,hy'⟩
      exact ⟨⟨j y,⟨hj y hy',hy⟩,hj' y hy'⟩,hy'⟩
    · rintro ⟨⟨t,⟨ht,ht'⟩,rfl⟩,hy⟩
      exact ⟨show F (x t) ∈ T by rw [spec t ht]; exact ht',hy⟩
  let q := fun y => max (x 0) (min y (x b))
  have hq : Continuous q := by unfold q; fun_prop
  have hq' : MapsTo q univ S :=
    fun _ _ => ⟨le_max_left _ _,max_le hlr.le (min_le_right _ _)⟩
  refine ⟨F ∘ q,continuousOn_univ.mp (hF.comp hq.continuousOn hq'),fun t ht => ?_⟩
  rw [Function.comp_apply,show q (x t) = x t from by
    simp only [q,min_eq_left (im ht).2,max_eq_right (im ht).1],spec _ ht]

theorem square (hb : 0 < b) (hx : ContinuousOn x (Icc 0 b))
    (hv : ContinuousOn v (Icc 0 b)) (hm : StrictMonoOn x (Icc 0 b))
    (dx : ∀ t ∈ Ioo 0 b, HasDerivAt x (v t) t)
    (dv : ∀ t ∈ Ioo 0 b, HasDerivAt v (-x t-g (x t)*v t+U) t)
    (hg : Continuous g) (hc : Continuous P)
    (hp : ∀ t ∈ Icc 0 b, P (x t) = v t)
    (hn : ∀ t ∈ Icc 0 b, 0 ≤ v t) : Profile g P U (x 0) (x b) := by
  let f := fun y => 2*(-y-g y*P y+U)
  have hf : Continuous f := by unfold f; fun_prop
  let F := fun y => ∫ z in (x 0)..y, f z
  have dF (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  let K := fun t => (v t)^2 - F (x t)
  have hK : ContinuousOn K (Icc 0 b) :=
    (hv.pow 2).sub ((show Continuous F from continuous_iff_continuousAt.mpr
      fun y => (dF y).continuousAt).comp_continuousOn hx)
  have dK (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt K 0 t := by
    convert ((dv t ht).pow 2).sub ((dF (x t)).comp t (dx t ht)) using 1 <;> first | rfl | skip
    simp only [f,hp t (Ioo_subset_Icc_self ht)]
    ring
  have constant (t : ℝ) (ht : t ∈ Icc 0 b) : K t = K 0 := by
    rcases ht.1.eq_or_lt with e|e
    · rw [← e]
    obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope K (fun _ => 0) e
      (hK.mono (Icc_subset_Icc_right ht.2))
      (fun i hi => dK i ⟨hi.1,hi.2.trans_le ht.2⟩)
    rw [sub_zero,eq_div_iff e.ne'] at hs
    linarith
  have eq (y : ℝ) (hy : y ∈ Icc (x 0) (x b)) : (P y)^2 = F y + K 0 := by
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hb.le hx hy
    rw [hp t ht,← constant t ht]
    unfold K
    ring
  have D (y : ℝ) (hy : y ∈ Icc (x 0) (x b)) :
      HasDerivWithinAt (fun z => (P z)^2) (f y) (Icc (x 0) (x b)) y :=
    ((dF y).add_const (K 0)).hasDerivWithinAt.congr eq (eq _ hy)
  refine ⟨?_,?_,D⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hb.le hx hy
    rw [hp t ht]
    exact hn t ht
  have hlr := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlr)]
  exact ⟨fun y hy => (D y hy).differentiableWithinAt,
    hf.continuousOn.congr fun y hy => (D y hy).derivWithin (uniqueDiffOn_Icc hlr y hy)⟩

end Rotor.Join
end
