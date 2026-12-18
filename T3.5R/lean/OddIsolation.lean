import OddCycles

/-! Isolation in the phase plane. A periodic image is compact, and two
distinct periodic images are disjoint by uniqueness. Finiteness then
provides a single open neighborhood of the entire periodic image. -/
open Set
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {Γ : Set (ℝ × ℝ)}

def IsLimitCycle (μ : Model) (Γ : Set (ℝ × ℝ)) : Prop :=
  Orbit μ Γ ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
    ∀ Λ, Orbit μ Λ → Λ ≠ Γ → Disjoint U Λ

/-- The orbit is the continuous image of one compact period interval. -/
theorem Orbit.compact (h : Orbit μ Γ) : IsCompact Γ := by
  obtain ⟨x,y,p,hp,hx,hy,hd,_,rfl⟩ := h
  let q := fun t => (x t,y t)
  have hc : Continuous q := continuous_iff_continuousAt.mpr
    (fun t => (hd t).vector.continuousAt)
  have he : range q = q '' Icc 0 p := by
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      let s := toIcoMod hp 0 t
      obtain ⟨hs,n,hn⟩ := (toIcoMod_eq_iff hp).mp
        (show toIcoMod hp 0 t = s from rfl)
      have hm : s ∈ Ico 0 p := by simpa only [zero_add] using hs
      refine ⟨s,Ico_subset_Icc_self hm,?_⟩
      exact Prod.ext ((congrArg x hn).trans (hx.zsmul n s)).symm
        ((congrArg y hn).trans (hy.zsmul n s)).symm
    · exact image_subset_range _ _
  exact he.symm ▸ isCompact_Icc.image hc

theorem Admissible.finite_orbits (h : Admissible μ) : {Γ | Orbit μ Γ}.Finite := by
  have hs := (distinct_cycles μ).trans (h.cycles.trans (cap_le μ.c))
  apply finite_of_encard_le_coe (k := 3)
  simpa only [Nat.cast_ofNat] using hs

theorem Admissible.limit_cycle (h : Admissible μ) : IsLimitCycle μ Γ ↔ Orbit μ Γ := by
  refine ⟨fun hc => hc.1,fun ho => ⟨ho,?_⟩⟩
  let others := {Λ | Orbit μ Λ ∧ Λ ≠ Γ}
  have hf : others.Finite := h.finite_orbits.subset (fun _ hb => hb.1)
  have hc : IsClosed (⋃₀ others) :=
    hf.isClosed_sUnion (fun _ hb => (Orbit.compact hb.1).isClosed)
  refine ⟨(⋃₀ others)ᶜ,hc.isOpen_compl,?_,?_⟩
  · intro z hz he
    obtain ⟨Λ,hΛ,hz'⟩ := mem_sUnion.mp he
    exact hΛ.2 ((Orbit.common hΛ.1 ho hz' hz))
  · intro Λ hΛ hn
    exact disjoint_left.mpr fun _ hz hz' => hz (mem_sUnion.mpr ⟨Λ,⟨hΛ,hn⟩,hz'⟩)

end Rotor.OddOrbit
end
