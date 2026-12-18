module

public import ArcLink
public import LevelBranch

/-!
# Reconstructing the two monotone sides of a peak

All interior ordinate derivatives are obtained from inverse levels.
At the base only a parametrized patch is used. The peak and both axial
endpoints can therefore be included in the comparison argument.
-/

@[expose] public section
open Set
namespace Septic.ArcLink
open Septic.Physical Septic.Profile Septic.Transport
noncomputable section

variable {ε a b c l r z p t : ℝ} {u A B : ℝ → ℝ → ℝ}

theorem Data.of_levels
    (hl : ∀ x ∈ Ioo p t, Levels x t u A B
      (phi ε a b c) (k ε a b c) (k₁ ε a b c) (k₂ ε a b c))
    (hp : 0 ≤ p) (hpt : p < t) (ha : 0 < A p t) (hb : 0 < B p t)
    (pa : Patch A (Icc p t) p t) (pb : Patch B (Icc p t) p t)
    (hpk : Peak ε a b c (fun v => u v t) l r z)
    (aboveBase : above (phi ε a b c) A p t = r)
    (belowBase : below (phi ε a b c) B p t = l)
    (hz : z = phi ε a b c t) : Data ε a b c p t u A B l r z := by
  have branches (x) (hx : x ∈ Ioo p t) := physical_branches hl hp ha hb pa pb hx
  refine ⟨hp,hpt,hpk,?_,fun x hx => (branches x hx).1,fun x hx => (branches x hx).2,hl⟩
  obtain ⟨s,hps,hst⟩ := exists_between hpt
  have hs : s ∈ Ioo p t := ⟨hps,hst⟩
  have H := hl s hs
  obtain ⟨ua,ub⟩ := branches s hs
  have ac : ContinuousOn (fun x => A x t) (Icc p s) :=
    fun x hx => ((ua.patch x hx).distances hx).1
  have bc : ContinuousOn (fun x => B x t) (Icc p s) :=
    fun x hx => ((ub.patch x hx).distances hx).1
  have hφ : Continuous (phi ε a b c) := by unfold phi F; fun_prop
  have sub : Icc p t ⊆ Icc p s ∪ Icc s t := by
    intro x hx
    rcases le_total x s with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  have ay : ContinuousOn (fun x => above (phi ε a b c) A x t) (Icc p t) :=
    ((ac.add hφ.continuousOn).union_of_isClosed H.aboveC isClosed_Icc isClosed_Icc).mono sub
  have by' : ContinuousOn (fun x => below (phi ε a b c) B x t) (Icc p t) :=
    ((hφ.continuousOn.sub bc).union_of_isClosed H.belowC isClosed_Icc isClosed_Icc).mono sub
  have ad : StrictAntiOn (fun x => above (phi ε a b c) A x t) (Icc p t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ay
    rw [interior_Icc]
    intro x hx
    obtain ⟨v,hpv,hvx⟩ := exists_between hx.1
    have G := (hl v ⟨hpv,hvx.trans hx.2⟩).upper
    rw [(G.dy x ⟨hvx,hx.2⟩).deriv]
    exact div_neg_of_neg_of_pos neg_one_lt_zero (G.ap x ⟨hvx.le,hx.2⟩)
  have bd : StrictMonoOn (fun x => below (phi ε a b c) B x t) (Icc p t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) by'
    rw [interior_Icc]
    intro x hx
    obtain ⟨v,hpv,hvx⟩ := exists_between hx.1
    have G := (hl v ⟨hpv,hvx.trans hx.2⟩).upper
    rw [(G.dz x ⟨hvx,hx.2⟩).deriv]
    exact div_pos one_pos (G.bp x ⟨hvx.le,hx.2⟩)
  have atop : above (phi ε a b c) A t t = z := by rw [above,H.vanishA,zero_add,hz]
  have btop : below (phi ε a b c) B t t = z := by rw [below,H.vanishB,sub_zero,hz]
  intro x hx
  have hxl := Ioo_subset_Icc_self hx
  have hpl := left_mem_Icc.mpr hpt.le
  have htl := right_mem_Icc.mpr hpt.le
  exact ⟨⟨atop.ge.trans (ad hxl htl hx.2).le,(ad hpl hxl hx.1).le.trans aboveBase.le⟩,
    ⟨belowBase.ge.trans (bd hpl hxl hx.1).le,(bd hxl htl hx.2).le.trans btop.le⟩⟩

theorem Data.of_zero
    (hl : ∀ x ∈ Ioo 0 t, Levels x t u A B
      (phi ε a b c) (k ε a b c) (k₁ ε a b c) (k₂ ε a b c))
    (ht : 0 < t) (ha : 0 < A 0 t) (hb : 0 < B 0 t)
    (pa : Patch A (Icc 0 t) 0 t) (pb : Patch B (Icc 0 t) 0 t)
    (hpk : Peak ε a b c (fun v => u v t) (-(B 0 t)) (A 0 t) (phi ε a b c t)) :
    Data ε a b c 0 t u A B (-(B 0 t)) (A 0 t) (phi ε a b c t) := by
  exact Data.of_levels hl le_rfl ht ha hb pa pb hpk
    (by simp [above,phi,F]) (by simp [below,phi,F]) rfl

end
end Septic.ArcLink
end
