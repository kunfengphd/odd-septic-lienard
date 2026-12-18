import BasinBarrier

/-! Recover a signed graph from an actual periodic orbit. Reduction
modulo a full period certifies that no additional right-hand branches
are missing. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {p : ℝ}

theorem exists_barrier (hp : p ∈ returnZeros μ) :
    ∃ Γ g, Barrier μ p Γ g := by
  have hr := zero_iff_matched.mp hp
  obtain ⟨Γ,hΓ,hpΓ,_,_,X,Y,l,P,hP,hX,hY,ode,he,hy,hpos,hneg,hzeros⟩ :=
    hr.close_details
  have hxl : X l = 0 := (hzeros l).mpr ⟨0,by simp⟩
  have hxr : X (l+P) = 0 := by rw [hX l,hxl,neg_zero]
  have hyr : Y (l+P) = -p := by rw [hY l,hy]
  have ht := lt_add_of_pos_right l hP
  obtain ⟨τ,hl,hR,_,hg⟩ :=
    closed_graph ht (fun t _ => ode t) hxl hxr hpos
  rw [hy,hyr] at hR hg
  let f := arc X τ
  have points (z : ℝ) (hz : z ∈ Icc l (l+P)) : 0 ≤ X z ∧ Y z ∈ Icc (-p) p := by
    have hm : StrictAntiOn Y (Icc l (l+P)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun j _ => (ode j).dy.continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht'
      rw [(ode t).dy.deriv]
      exact neg_neg_of_pos (hpos t ht')
    refine ⟨?_,hyr.symm.trans_le (hm.antitoneOn hz (right_mem_Icc.mpr ht.le) hz.2),
      (hm.antitoneOn (left_mem_Icc.mpr ht.le) hz hz.1).trans_eq hy⟩
    rcases hz.1.eq_or_lt with e|a
    · rw [← e,hxl]
    rcases hz.2.eq_or_lt with e|b
    · rw [e,hxr]
    exact (hpos z ⟨a,b⟩).le
  have sym (x y : ℝ) (h : (x,y) ∈ Γ) : (-x,-y) ∈ Γ := by
    rw [he] at h ⊢
    obtain ⟨t,ht'⟩ := h
    obtain ⟨hx',hy'⟩ := Prod.mk.inj ht'
    exact ⟨t+P,Prod.ext ((hX t).trans (congrArg Neg.neg hx'))
      ((hY t).trans (congrArg Neg.neg hy'))⟩
  refine ⟨Γ,rim p f,hr.top,hΓ,hpΓ,fun x y => ⟨sym x y,fun e => by simpa using sym _ _ e⟩,
    rim_cont hg,?_,fun _ => (rim_sign hg _).1,fun _ => (rim_sign hg _).2.1,
    fun _ => (rim_sign hg _).2.2⟩
  intro x hx y
  rw [he]
  constructor
  · rintro ⟨t,ht'⟩
    have periodic : Function.Periodic (fun s => (X s,Y s)) (2*P) :=
      fun s => Prod.ext (hX.periodic_two_mul s) (hY.periodic_two_mul s)
    obtain ⟨s,hs,eq⟩ := periodic.exists_mem_Ico (mul_pos two_pos hP) t l
    obtain ⟨xs,ys⟩ := Prod.mk.inj (eq.symm.trans ht')
    have hs' : s ∈ Icc l (l+P) := ⟨hs.1,le_of_not_gt fun hu =>
      (hneg s ⟨hu,hs.2⟩).not_ge (xs.symm ▸ hx)⟩
    have hb := abs_le.mpr (points _ hs').2
    rw [← xs,← ys,rim_core f hb]
    unfold f arc
    rw [hl _ hs']
  · intro hz
    have hy' : |y| ≤ p := le_of_not_gt fun hlt =>
      ((rim_sign hg y).2.1.mpr hlt).not_ge (hz ▸ by positivity)
    obtain ⟨ha,hb⟩ := hR y (abs_le.mp hy')
    rw [rim_core f hy'] at hz
    unfold f arc at hz
    exact ⟨τ y,Prod.ext (show X (τ y) = x by nlinarith [(points _ ha).1]) hb⟩

end Rotor.DGlobal
