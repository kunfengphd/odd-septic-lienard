import BasinCurve

/-! A state on a periodic orbit stays there. Uniqueness for the reversed
field excludes hitting a periodic orbit in finite time from outside it. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {x y : ℝ → ℝ} {s p : ℝ} {Γ : Set (ℝ × ℝ)} {g : ℝ → ℝ}

theorem reverse_path (ode : ∀ i ≥ 0, SolvesAt μ x y i) (_hs : 0 ≤ s) :
    Shift.Path (-(field μ)) 0 (fun i => (x (s-i),y (s-i))) (x s,y s) s := by
  refine ⟨by simp,?_⟩
  intro i hi
  have h := ode (s-i) (sub_nonneg.mpr hi.2)
  have hh := h.vector.scomp i ((hasDerivAt_id' i).const_sub s)
  simpa only [Shift.Law,Pi.zero_apply,add_zero,Pi.neg_apply,Function.comp_def,
    neg_one_smul] using hh

theorem orbit_invariant (hg : Orbit μ Γ) (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hs : 0 ≤ s) :
    (x s,y s) ∈ Γ ↔ (x 0,y 0) ∈ Γ := by
  obtain ⟨X,Y,_,_,_,_,ho,_,he⟩ := hg
  rw [he]
  constructor
  · rintro ⟨t,ht⟩
    let f := fun i => X (i + (t-s))
    let g := fun i => Y (i + (t-s))
    have hk (i : ℝ) (_hi : 0 ≤ i) : SolvesAt μ f g i := (ho _).shift
    have eq : (f s,g s) = (x s,y s) := by simpa only [f,g,add_sub_cancel] using ht
    have rev := reverse_path hk hs
    rw [eq] at rev
    have hq := Shift.Path.unique (field_C1 μ).neg (show Continuous (0 : ℝ → ℝ × ℝ)
      from continuous_const) rev (reverse_path ode hs) (right_mem_Icc.mpr hs)
    exact ⟨t-s,by simpa only [f,g,sub_self,zero_add] using hq⟩
  · rintro ⟨t,ht⟩
    have hk (i : ℝ) (_hi : i ∈ Icc 0 s) :
        SolvesAt μ (fun j => X (j+t)) (fun j => Y (j+t)) i := (ho _).shift
    obtain ⟨hx,hy⟩ := Prod.mk.inj ht
    have hv := odd_unique hk (fun i hi => ode i hi.1) (by simpa using hx) (by simpa using hy)
    exact ⟨s+t,hv (right_mem_Icc.mpr hs)⟩

theorem constant_side {f : ℝ → ℝ} (hs : 0 ≤ s) (hc : ContinuousOn f (Icc 0 s))
    (hz : ∀ i ∈ Icc 0 s, f i = 0 ↔ f 0 = 0) :
    (0 < f 0 ↔ 0 < f s) ∧ (f 0 < 0 ↔ f s < 0) := by
  have hlast := hz _ (right_mem_Icc.mpr hs)
  have npos (h₀ : 0 ≤ f 0) (h₁ : f s ≤ 0) : f 0 = 0 ∧ f s = 0 := by
    obtain ⟨i,hi,he⟩ := intermediate_value_Icc' hs hc (show (0:ℝ) ∈ Icc (f s) (f 0) from ⟨h₁,h₀⟩)
    exact ⟨(hz _ hi).mp he,hlast.mpr ((hz _ hi).mp he)⟩
  have nneg (h₀ : f 0 ≤ 0) (h₁ : 0 ≤ f s) : f 0 = 0 ∧ f s = 0 := by
    obtain ⟨i,hi,he⟩ := intermediate_value_Icc hs hc (show (0:ℝ) ∈ Icc (f 0) (f s) from ⟨h₀,h₁⟩)
    exact ⟨(hz _ hi).mp he,hlast.mpr ((hz _ hi).mp he)⟩
  exact ⟨⟨fun h => lt_of_not_ge fun k => h.ne' (npos h.le k).1,
    fun h => lt_of_not_ge fun k => h.ne' (nneg k h.le).2⟩,
    ⟨fun h => lt_of_not_ge fun k => h.ne (nneg h.le k).1,
    fun h => lt_of_not_ge fun k => h.ne (npos k h.le).2⟩⟩

theorem Barrier.side (br : Barrier μ p Γ g) (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : ∀ i ∈ Icc 0 s, 0 ≤ x i) :
    (x 0 ^ 2 / 2 < g (y 0) ↔ x s ^ 2 / 2 < g (y s)) ∧
    (g (y 0) < x 0 ^ 2 / 2 ↔ g (y s) < x s ^ 2 / 2) := by
  let f := fun i => x i ^ 2 / 2 - g (y i)
  have cx : ContinuousOn x (Icc 0 s) := fun _ hi => (ode _ hi.1).dx.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (Icc 0 s) := fun _ hi => (ode _ hi.1).dy.continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc 0 s) := ((cx.pow 2).div_const _).sub (br.cont.comp_continuousOn cy)
  have hf (i : ℝ) (hi : i ∈ Icc 0 s) : f i = 0 ↔ f 0 = 0 := by
    unfold f
    rw [sub_eq_zero,sub_eq_zero,← br.graph _ (hx i hi),← br.graph _ (hx 0 (left_mem_Icc.mpr hs))]
    exact orbit_invariant br.orbit ode hi.1
  obtain ⟨hu,hv⟩ := constant_side hs cf hf
  simpa only [f,sub_neg,sub_pos] using And.intro hv hu

end Rotor.DGlobal
