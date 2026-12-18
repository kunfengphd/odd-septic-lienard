import D3Branch
import EdgeTheorem

/-! Identification with the unique global threshold and sharp regularity. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit DGlobal

variable {μ : Model} {n : ℕ} {d : ℝ}

theorem Profile.edge {B Z : ℝ → ℝ} (p : WLead.Profile μ n d B Z)
    (h : coeff μ) (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ q ∈ μ.tail, n ≤ q.1) :
    Edge.Data (n-2) d B (Bstar μ) := by
  refine ⟨by omega,hd,p.smooth,(kappa_pos hn).trans_eq p.value.symm,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha using Bstar_right h ha
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds p.stationary] with ρ hρ hp
    obtain ⟨hB,hZ,hL,he,ht⟩ := hp
    obtain ⟨h₁,h₂⟩ := scaled_stationary hZ he ht
    exact scaled_frontier h hn hd hl hρ hB hL h₁ h₂

theorem edge_data (h : coeff μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) :
    ∃ β, β 0 = kappa n ∧ Edge.Data (n-2) d β (Bstar μ) := by
  obtain ⟨B,Z,p⟩ := continuation hn hd hl hs
  exact ⟨B,p.value,p.edge h hn hd hl⟩

theorem appendix_D3 (h : coeff μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) :
    (∀ a, Frontier (OddSharp.adjust μ a 0 0) (Bstar μ a)) ∧
    (∃ B Z, WLead.Profile μ n d B Z ∧ Edge.Data (n-2) d B (Bstar μ)) ∧
    Edge.Regularity (n-2) d (kappa n) (Bstar μ) := by
  obtain ⟨B,Z,p⟩ := continuation hn hd hl hs
  have he := p.edge h hn hd hl
  exact ⟨Bstar_spec h,⟨B,Z,p,he⟩,p.value ▸ he.regularity⟩

end Rotor.WLead
end
