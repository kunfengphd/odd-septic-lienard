module
public import AxisExit
public import SectionOrder

@[expose] public section
/-!
# The intrinsic height domain is an upper interval

This is an unconditional consequence of the polynomial system. The
chart theorem needs only local smooth dependence near each realized
excursion.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c t l r s u v w z : ℝ} {x y X Y : ℝ → ℝ}

theorem heights_positive (ht : t ∈ heights ε a b c) : 0 < t := by
  obtain ⟨u,v,x,y,l,r,e,_,_⟩ := ht
  rw [← e.peak]
  exact div_pos (pow_pos (e.positive _ ⟨e.left,e.right⟩) 2) two_pos

theorem heights_upper : IsUpperSet (heights ε a b c) := by
  intro t v htv ht
  rcases htv.eq_or_lt with eq | lt
  · exact eq ▸ ht
  obtain ⟨u,w,h⟩ := ht
  have hr := right_iff.mpr (show ∃ z, realized ε a b c z u w from ⟨t,h⟩)
  obtain ⟨x,y,l,r,e,rfl,rfl⟩ := h
  exact e.higher hr.top (neg_pos.mp hr.bottom) lt

theorem heights_connected : (heights ε a b c).OrdConnected :=
  ⟨fun _ ht _ _ _ h => heights_upper h.1 ht⟩

theorem chart_of_extension (h : ∀ t ∈ heights ε a b c, ExtendsAt ε a b c t) :
    Chart ε a b c (heights ε a b c) (topEnd ε a b c) (botEnd ε a b c) :=
  chart_of_local heights_connected h

end
end Septic.Axis
end
