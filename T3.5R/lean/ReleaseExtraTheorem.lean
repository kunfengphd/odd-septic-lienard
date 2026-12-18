import ReleaseExtraLaw
import ReleaseJetRegular

/-! The release threshold as a consequence of the original ODE. No hypothesis
about the analytic germ of the displacement or the basin of a cycle is needed. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p₀ : Param} {c L ν Ωref cref : ℝ} {I : Set ℝ}

/-- For a given positive fold and calibrated speed window, the infimum defined
using forward trajectories has the regularity and traces in the release law. -/
theorem release (h : coeff μ) (hL : 0 < L) (hν : 0 < ν)
    (hI : IsOpen I) (hd : ∀ Ω ∈ I, 0 < damping ν Ωref cref Ω)
    (hf : Fold (vary (model μ p₀)) c) (hΩ : speed ν Ωref cref c ∈ I) :
    ∃ C T q : Param → ℝ, ∃ B : Point → ℝ, C p₀ = c ∧
      Chart μ p₀ L ν Ωref cref I C T q B ∧
      ReleaseJet.Regular C q B (threshold μ L ν Ωref cref I) p₀ ν Ωref cref := by
  obtain ⟨C,T,q,B,hC,w⟩ := construct h hL hν hI hd hf hΩ
  refine ⟨C,T,q,B,hC,w,ReleaseJet.regular hν w.analyticC w.analyticQ w.analyticB w.positive ?_⟩
  filter_upwards [w.access] with z hz
  exact hz.2.2.2.2.2

/-- The active domain and release theorem for the original polynomial family.
The only inputs are its coefficients, the strength and the speed calibration. -/
theorem theorem_eight {l : Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,d)::l)))) z) (a : ℝ) :
    let M := fromCoefficients ((N,d)::l) ε a 0 0 hε hs
    ∃ B₀, Frontier M B₀ ∧ ∀ b < B₀, ∃ c, Diagram (vary (model M (a,b))) c ∧
      ∀ {L ν Ωref cref : ℝ} {I : Set ℝ}, 0 < L → 0 < ν → IsOpen I →
        (∀ Ω ∈ I, 0 < damping ν Ωref cref Ω) → speed ν Ωref cref c ∈ I →
        ∃ C T q : Param → ℝ, ∃ B : Point → ℝ, C (a,b) = c ∧
        Chart M (a,b) L ν Ωref cref I C T q B ∧
        ReleaseJet.Regular C q B (threshold M L ν Ωref cref I) (a,b) ν Ωref cref := by
  let M := fromCoefficients ((N,d)::l) ε a 0 0 hε hs
  have h : coeff M := ⟨N,d,l,rfl,hN,hd,hl⟩
  obtain ⟨k,hk,_⟩ := h.exists_frontier
  refine ⟨k,hk,?_⟩
  intro b hb
  obtain ⟨c,⟨dgm,_⟩,_⟩ := hk.active b hb
  have dm : Diagram (vary (model M (a,b))) c := dgm
  exact ⟨c,dm,fun {L ν Ωref cref I} hL hν hI hd hΩ => release h hL hν hI hd dm.fold hΩ⟩

end Rotor.Release
end

#print axioms Rotor.Release.theorem_eight
