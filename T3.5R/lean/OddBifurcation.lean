import OddMain
import OddTwo
import OddMax
import OddDirection

/-! Consequences at a stationary zero. The exclusion for larger
parameters here is local in peak height. The counts at and just below
a positive critical parameter concern the whole phase plane. -/
open Set Filter
open scoped Topology ENat
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

variable {μ : Model} {t : ℝ}

/-- A graph over any sufficiently small peak neighborhood has two
points at lower nearby parameters. At larger nearby parameters there
are no zeros in one fixed neighborhood of the critical peak. -/
theorem pair_and_exclusion (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    (∀ S ∈ 𝓝 t, ∀ᶠ c in 𝓝[<] μ.c, ∃ x ∈ S, ∃ y ∈ S, x < t ∧ t < y ∧
      live (vary μ c) x ∧ live (vary μ c) y ∧ E (vary μ c) x = 0 ∧ E (vary μ c) y = 0) ∧
    ∃ S ∈ 𝓝 t, ∀ᶠ c in 𝓝[>] μ.c, ∀ x ∈ S, live (vary μ c) x ∧ E (vary μ c) x ≠ 0 := by
  obtain ⟨C,ha,he,h₁,h₂,_,hg⟩ := max_graph h hc hp hz hd
  obtain ⟨U,hU,V,hV,hq⟩ := mem_nhds_prod_iff.mp hg
  have hg' (c : ℝ) (hu : c ∈ U) (s : ℝ) (hv : s ∈ V) :
      live (vary μ c) s ∧ (E (vary μ c) s = 0 ↔ C s = c) := hq (show (c,s) ∈ U ×ˢ V from ⟨hu,hv⟩)
  constructor
  · intro S hS
    have H := (max_pairs ha h₁ h₂ (inter_mem hS hV)).1
    rw [he] at H
    filter_upwards [H,nhdsWithin_le_nhds hU] with c ht hu
    obtain ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,hl,hr,ex,ey⟩ := ht
    have ax := hg' c hu x hx'
    have ay := hg' c hu y hy'
    exact ⟨x,hx,y,hy,hl,hr,ax.1,ay.1,ax.2.mpr ex,ay.2.mpr ey⟩
  · have H := (max_pairs ha h₁ h₂ hV).2
    rw [he] at H
    refine ⟨V ∩ {x | C x ≤ μ.c},inter_mem hV H,?_⟩
    filter_upwards [nhdsWithin_le_nhds hU,self_mem_nhdsWithin] with c hu (hc' : μ.c < c)
    intro x hx
    have a := hg' c hu x hx.1
    exact ⟨a.1,fun e => (show C x ≤ μ.c from hx.2).not_gt (hc'.trans_eq (a.2.mp e).symm)⟩

theorem positive_fold (h : Admissible μ) (hc : 0 < μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    (0 < deriv (gap μ t) μ.c ∧ 0 < deriv (deriv (E μ)) t) ∧
    ({Γ | Orbit μ Γ}.encard = 1 ∧ ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 2) ∧
    (∀ᶠ c in 𝓝[<] μ.c, {Γ | Orbit (vary μ c) Γ}.encard = 2 ∧
      ∀ Γ, Orbit (vary μ c) Γ → multiplicity (vary μ c) Γ = 1) ∧
    ∃ S ∈ 𝓝 t, ∀ᶠ c in 𝓝[>] μ.c, ∀ x ∈ S, live (vary μ c) x ∧ E (vary μ c) x ≠ 0 := by
  obtain ⟨hl,hr⟩ := pair_and_exclusion h hc.le hp hz hd
  refine ⟨⟨transverse hp,direction h hc.le hp hz hd⟩, single_double h hc.le hp hz hd,?_,hr⟩
  filter_upwards [hl univ univ_mem,nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with c hw (hc' : 0 < c)
  obtain ⟨x,_,y,_,hx,hy,ha,hb,he,hf⟩ := hw
  exact two_cycles (μ := vary μ c) h hc'.le ha hb (hx.trans hy) he hf

end Rotor.OddRotate
end
