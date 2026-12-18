import D3Next
import WLeadQuadratic

/-! A two-term threshold expansion with analytic remainders, including
the corresponding expansion of the derivative in the physical parameter. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit

theorem two_terms {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ x in 𝓝 0, f x = f 0 + deriv f 0*x + x^2*R x := by
  obtain ⟨g,hg,he,hh⟩ := analytic_expansion ha
  obtain ⟨r,hr,_,hr'⟩ := analytic_expansion hg
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,hr'] with x hx hy
  rw [hx,hy,he]
  ring

theorem slope_derivative {f : ℝ → ℝ} (k : ℕ) (ha : AnalyticAt ℝ f 0) :
    deriv (Edge.slope k f) 0 = -((k:ℝ)+2)/(k:ℝ)*deriv f 0 := by
  have h := ha.differentiableAt.hasDerivAt
  have hd := (((h.const_mul ((k:ℝ)+1)).add
    ((hasDerivAt_id' (0:ℝ)).mul ha.deriv.differentiableAt.hasDerivAt)).neg.div_const (k:ℝ))
  exact hd.deriv.trans (by ring)

theorem refined_D3 {μ : Model} {n : ℕ} {d : ℝ}
    (h : DGlobal.coeff μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1) (hs : coefficient μ.tail n = d) :
    let k := n-2
    let K := kappa n
    let J := correction μ n d
    ∃ R S : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ S 0 ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ),
        Bstar μ (-(d*ρ^k)) = d*ρ^(k+1)*(K + J*ρ + ρ^2*R ρ) ∧
        deriv (Bstar μ) (-(d*ρ^k)) =
          -((k:ℝ)+1)/(k:ℝ)*K*ρ - ((k:ℝ)+2)/(k:ℝ)*J*ρ^2 + ρ^3*S ρ := by
  obtain ⟨B,Z,p⟩ := continuation hn hd hl (μ := μ) hs
  have he := p.edge h hn hd hl
  obtain ⟨R,hR,eR⟩ := two_terms p.smooth
  obtain ⟨S,hS,eS⟩ := two_terms he.slope_analytic
  refine ⟨R,S,hR,hS,?_⟩
  filter_upwards [he.left,he.response_left,nhdsWithin_le_nhds eR,
    nhdsWithin_le_nhds eS] with ρ ha hb hc hd'
  constructor
  · rw [ha,hc,p.value,p.correction_eq hn]
  · rw [hb,hd',slope_derivative _ p.smooth,Edge.slope,p.value,p.correction_eq hn]
    ring

end Rotor.WLead
end
