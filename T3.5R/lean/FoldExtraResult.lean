import FoldExtraLow

/-! Boundary regularity, two coefficient formulas and three simple cycles
for the original parameter family. The smallest power may be read off
from any sparse list of nonzero terms. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit

variable {μ : Model} {n : ℕ} {d : ℝ}

structure BoundaryAndSharpness (μ : Model) (n : ℕ) (d : ℝ) : Prop where
  positive : 0 < d
  globalBoundary : ∀ a, DGlobal.Frontier (OddSharp.adjust μ a 0 0) (Bstar μ a)
  chart : ∃ B Z, Profile μ n d B Z ∧ Edge.Data (n-2) d B (Bstar μ)
  regular : Edge.Regularity (n-2) d (kappa n) (Bstar μ)
  expansion :
    let k := n-2
    let K := kappa n
    let J := correction μ n d
    ∃ R S : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ S 0 ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ),
        Bstar μ (-(d*ρ^k)) = d*ρ^(k+1)*(K + J*ρ + ρ^2*R ρ) ∧
        deriv (Bstar μ) (-(d*ρ^k)) =
          -((k:ℝ)+1)/(k:ℝ)*K*ρ - ((k:ℝ)+2)/(k:ℝ)*J*ρ^2 + ρ^3*S ρ
  traces : n = 3 →
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[<] (0:ℝ)) (𝓝 (10/(21*d))) ∧
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[>] (0:ℝ)) (𝓝 0)
  sharp : ∃ a b c : ℝ, a < 0 ∧ 0 < b ∧ c < 0 ∧ ThreeBranches μ n d a b c
  tiny : ∀ δ : ℝ, 0 < δ → ∃ a ∈ Ioo (-δ) 0, ∃ b ∈ Ioo 0 δ, ∃ c ∈ Ioo (-δ) 0,
    OddSharp.Realizes (OddSharp.adjust μ a b c) δ

theorem boundary_sharp (h : DGlobal.coeff μ) (hn : 3 ≤ n)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1) (hs : coefficient μ.tail n = d) (hd : d ≠ 0) :
    BoundaryAndSharpness μ n d := by
  have hp := lowest_positive h.adm hl hs hd
  obtain ⟨hb,hc,hr⟩ := appendix_D3 h hn hp hl hs
  refine ⟨hp,hb,hc,hr,refined_D3 h hn hp hl hs,?_,analytic_three h.adm hn hp hl hs,
    fun _ hδ => OddSharp.attain h.adm hδ⟩
  intro he
  subst n
  exact threshold_second_general h hs hd

theorem sparse_boundary (h : DGlobal.coeff μ)
    (hs : ∀ p ∈ μ.tail, coefficient μ.tail p.1 ≠ 0) :
    ∃ n, 3 ≤ n ∧ (∀ p ∈ μ.tail, n ≤ p.1) ∧
      BoundaryAndSharpness μ n (coefficient μ.tail n) := by
  classical
  have he : ∃ i : ℕ, ∃ b, (i,b) ∈ μ.tail := by
    obtain ⟨N,D,l,e,_⟩ := h
    exact ⟨N,D,by rw [e]; simp⟩
  obtain ⟨b,hb⟩ := Nat.find_spec he
  have hl : ∀ p ∈ μ.tail, Nat.find he ≤ p.1 := by
    rintro ⟨j,c⟩ hj
    exact Nat.find_min' he ⟨c,hj⟩
  have hn : 3 ≤ Nat.find he := h.adm.1 _ hb
  exact ⟨Nat.find he,hn,hl,boundary_sharp h hn hl rfl (hs _ hb)⟩

/-- Choose n as the smallest power stored. No sign condition beyond the
shape inequality and standard nonvanishing at the two ends is needed. -/
theorem section_six {l : Tail} {N : ℕ} {D ε : ℝ}
    (hN : 3 ≤ N) (hD : D ≠ 0) (hl : ∀ p ∈ l, 3 ≤ p.1 ∧ p.1 < N)
    (hε : 0 < ε)
    (hshape : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,D)::l)))) z)
    (hn : 3 ≤ n) (hm : ∀ p ∈ (N,D)::l, n ≤ p.1)
    (hs : coefficient ((N,D)::l) n = d) (hd : d ≠ 0) :
    BoundaryAndSharpness (fromCoefficients ((N,D)::l) ε 0 0 0 hε hshape) n d :=
  boundary_sharp ⟨N,D,l,rfl,hN,hD,hl⟩ hn hm hs hd

end Rotor.WLead
end
