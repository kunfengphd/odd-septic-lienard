module
public import ArcSource
public import PhysicalBound

@[expose] public section
/-!
# Passing from a closed graph to both inverse branches

At the upper endpoint of the height interval the level is tangent.
We use compactness on each side of the peak for continuity up to that
level. The implicit-function argument is only used away from it.
-/
open Set Filter
open scoped Topology
namespace Septic.Axis
open Septic.Physical Septic.Transport Septic.Profile
noncomputable section
variable {ε a b c l r t z d : ℝ} {u A B : ℝ → ℝ → ℝ}

theorem continuous_selection {f s : ℝ → ℝ} {I J : Set ℝ}
    (hc : IsCompact I) (hf : ContinuousOn f I) (hi : InjOn f I)
    (h : ∀ x ∈ J, s x ∈ I ∧ f (s x) = x) : ContinuousOn s J := by
  have hd := continuous_inverse_on_compact hc hf hi.leftInvOn_invFunOn
  have sub : J ⊆ f '' I := fun x hx => ⟨s x,(h x hx).1,(h x hx).2⟩
  apply (hd.mono sub).congr
  intro x hx
  exact (hi.leftInvOn_invFunOn (h x hx).1).symm.trans
    (congrArg (Function.invFunOn f I) (h x hx).2)

def straddles (ε a b c : ℝ) (u A B : ℝ → ℝ → ℝ) (l r t : ℝ) :=
  ∀ x ∈ Icc 0 t,
    above (phi ε a b c) A x t ∈ Icc (phi ε a b c t) r ∧
    u (above (phi ε a b c) A x t) t = x ∧
    below (phi ε a b c) B x t ∈ Icc l (phi ε a b c t) ∧
    u (below (phi ε a b c) B x t) t = x

theorem side_equations (h : ∀ᶠ v in 𝓝 t, ∃ l r, straddles ε a b c u A B l r v)
    (hd : d ∈ Ioo 0 t) :
    Inverse.Solves u (above (phi ε a b c) A) d t ∧
    Inverse.Solves u (below (phi ε a b c) B) d t := by
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), p.1 ∈ Icc (0:ℝ) p.2 := by
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), 0 < p.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds hd.1)
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), p.1 < p.2 :=
      continuousAt_fst.eventually_lt continuousAt_snd hd.2
    exact (h₁.and h₂).mono fun _ hp => ⟨hp.1.le,hp.2.le⟩
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), ∃ l r, straddles ε a b c u A B l r p.2 :=
    (show Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (d,t)) (𝓝 t) from continuousAt_snd).eventually h
  constructor <;> filter_upwards [ha,hh] with p hp hq <;> obtain ⟨_,_,S⟩ := hq
  · exact (S p.1 hp).2.1
  · exact (S p.1 hp).2.2.2

theorem levels_of_graph
    (G : ClosedGraph ε a b c (fun y => u y t) l r)
    (K : Peak ε a b c (fun y => u y t) l r (phi ε a b c t))
    (ht : ∀ᶠ v in 𝓝 t, u (phi ε a b c v) v = v)
    (S : straddles ε a b c u A B l r t)
    (Sn : ∀ᶠ v in 𝓝 t, ∃ l r, straddles ε a b c u A B l r v)
    (charts : ∀ y ∈ Ioo l r, ∀ x, u y t = x →
      Transport.Chart u (phi ε a b c) (k ε a b c) (k₁ ε a b c) (k₂ ε a b c) x y t)
    (cont : ∀ x ∈ Ioo 0 t, ContinuousAt (Function.uncurry A) (x,t) ∧
      ContinuousAt (Function.uncurry B) (x,t))
    (hd : d ∈ Ioo 0 t) :
    Levels d t u A B (phi ε a b c) (k ε a b c) (k₁ ε a b c) (k₂ ε a b c) := by
  have hi := K.inside
  have hz := ht.self_of_nhds
  have sel := fun x (hx : x ∈ Icc d t) => S x ⟨hd.1.le.trans hx.1,hx.2⟩
  have hsub (x : ℝ) (hx : x ∈ Ico d t) : x ∈ Ioo 0 t := ⟨hd.1.trans_le hx.1,hx.2⟩
  have inner (x : ℝ) (hx : x ∈ Icc d t) :
      above (phi ε a b c) A x t ∈ Ioo l r ∧ below (phi ε a b c) B x t ∈ Ioo l r := by
    obtain ⟨ha,ea,hb,eb⟩ := sel x hx
    have hx' := (hd.1.trans_le hx.1).ne'
    refine ⟨⟨hi.1.trans_le ha.1,ha.2.lt_of_ne ?_⟩,⟨hb.1.lt_of_ne ?_,hb.2.trans_lt hi.2⟩⟩
    · intro e
      rw [e] at ea
      exact hx' (ea.symm.trans G.upper)
    · intro e
      rw [← e] at eb
      exact hx' (eb.symm.trans G.lower)
  have pos (x : ℝ) (hx : x ∈ Ico d t) : 0 < A x t ∧ 0 < B x t := by
    have hx' := Ico_subset_Icc_self hx
    obtain ⟨ha,ea,hb,eb⟩ := sel x hx'
    obtain ⟨ia,ib⟩ := inner x hx'
    have au := ha.1.lt_of_ne (fun h => hx.2.ne (ea.symm.trans ((congrArg (fun y => u y t) h.symm).trans hz)))
    have bl := hb.2.lt_of_ne (fun h => hx.2.ne (eb.symm.trans ((congrArg (fun y => u y t) h).trans hz)))
    have a' := (K.upperSign _ ⟨au,ia.2⟩).2
    have b' := (K.lowerSign _ ⟨ib.1,bl⟩).2
    rw [ea] at a'
    rw [eb] at b'
    unfold above at a'
    unfold below at b'
    constructor <;> linarith
  obtain ⟨ha,ea,hb,eb⟩ := sel t (right_mem_Icc.mpr hd.2.le)
  have hA := K.decreasing.injOn ha (left_mem_Icc.mpr hi.2.le) (ea.trans hz.symm)
  have hB := K.increasing.injOn hb (right_mem_Icc.mpr hi.1.le) (eb.trans hz.symm)
  refine ⟨hd.2,ht,by simpa [above] using hA,by simpa [below] using hB,?_,?_,?_,
    fun x hx => (pos x hx).1,fun x hx => (pos x hx).2,
    fun x hx => (cont x (hsub x hx)).1,fun x hx => (cont x (hsub x hx)).2,
    fun x hx => (side_equations Sn (hsub x hx)).1,
    fun x hx => (side_equations Sn (hsub x hx)).2⟩
  · exact continuous_selection isCompact_Icc (G.cont.mono (Icc_subset_Icc hi.1.le le_rfl))
      K.decreasing.injOn (fun x hx => ⟨(sel x hx).1,(sel x hx).2.1⟩)
  · exact continuous_selection isCompact_Icc (G.cont.mono (Icc_subset_Icc le_rfl hi.2.le))
      K.increasing.injOn (fun x hx => (sel x hx).2.2)
  · intro x hx y hy
    rcases hy with h|h
    · rw [show y = above (phi ε a b c) A x t from h]
      exact charts _ (inner x hx).1 _ (sel x hx).2.1
    · rw [show y = below (phi ε a b c) B x t from h]
      exact charts _ (inner x hx).2 _ (sel x hx).2.2.2

end
end Septic.Axis
end
