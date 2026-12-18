import MCorrectionValues
import D3Threshold

/-! Identification of the analytic germs with the global thresholds of
the physical septic family. Only the effective strength must be small. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.Drift.Seventh
open OddOrbit OddRotate OddSharp WLead DGlobal

theorem physicalB :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ μ : Model, μ.tail = [(3,1)] → ∀ α : ℝ, 0 < α → μ.ε*α^3 = η →
        Bstar μ (-7*α/4) / α^2 =
          35/48 + (-(164/3)*(343/301989888))*η^2 + η^4*R η ∧
        Bstar μ (-7*α/4) < 5*(-7*α/4)^2/21 := by
  obtain ⟨B,Z,R,hr,hn⟩ := correctedB
  have ht := hr.track.2.2.2.2.2.1
  have hpos : ∀ᶠ η in 𝓝 (0:ℝ), 0 < B η :=
    hr.track.2.2.1.continuousAt.eventually (eventually_gt_nhds
      (by rw [hr.track.1]; norm_num : 0 < B 0))
  refine ⟨R,hr.remainder,?_⟩
  filter_upwards [hn,nhdsWithin_le_nhds hpos,nhdsWithin_le_nhds ht,
    nhdsWithin_le_nhds hr.identity] with η hu hb hs he
  intro μ hμ α hα hη
  have hs' : Stationary 1 η (a 0) (B η) 0 (Z η) := hs
  have hc : critical (adjust μ (-7*α/4) (α^2*B η) 0) (α*Z η/2) :=
    hs'.physical hμ hα (by rw [← hη,mul_one]) (by rw [← hη]; unfold a; ring)
      (by rw [← hη]; ring) (by ring)
  have hm : coeff μ := septic_coeff hμ 0 0 0
  have hneg : -7*α/4 < 0 := by linarith
  rw [identify hm hneg (by positivity) hc]
  constructor
  · rw [← he]
    field_simp
  have hk := mul_lt_mul_of_pos_left hu.2 (sq_pos_of_pos hα)
  linarith

theorem weak_domain :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ μ : Model, μ.tail = [(3,1)] → μ.a < 0 →
      μ.ε*(-4*μ.a/7)^3 = η → (∃ K, Fold (vary μ) K) →
      μ.b < Bstar μ μ.a ∧ Bstar μ μ.a < 5*μ.a^2/21 := by
  obtain ⟨R,_,hr⟩ := physicalB
  filter_upwards [hr] with η hη
  intro μ hμ ha ht hf
  have hm : coeff μ := septic_coeff hμ 0 0 0
  have hu := (hη μ hμ (-4*μ.a/7) (by linarith) ht).2
  rw [show -7*(-4*μ.a/7)/4 = μ.a by ring] at hu
  exact ⟨((Bstar_spec hm μ.a).exactDomain μ.b).mp hf,hu⟩

theorem physicalC (t : ℝ) (ht : t < 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ μ : Model, μ.tail = [(3,1)] → ∀ α : ℝ, 0 < α → μ.ε*α^3 = η →
        Diagram (vary (adjust μ (α*a t) (α^2*b t) 0))
          (α^3*(c t + C t*η^2 + η^4*R η)) := by
  obtain ⟨B,Z,R,hr,_⟩ := correctedC t ht.le
  have hp : ∀ᶠ η in 𝓝 (0:ℝ), 0 < B η :=
    hr.track.2.2.1.continuousAt.eventually (eventually_gt_nhds
      (by rw [hr.track.1,c]; linarith : 0 < B 0))
  refine ⟨R,hr.remainder,?_⟩
  filter_upwards [nhdsWithin_le_nhds hp,nhdsWithin_le_nhds hr.track.2.2.2.2.2.1,
    nhdsWithin_le_nhds hr.identity] with η hb hs he
  intro μ hμ α hα hη
  have hs' : Stationary 1 η (a t) (b t) (B η) (Z η) := hs
  have hc : critical (adjust μ (α*a t) (α^2*b t) (α^3*B η)) (α*Z η/2) :=
    hs'.physical hμ hα (by rw [← hη,mul_one]) (by rw [← hη]; ring)
      (by rw [← hη]; ring) (by rw [← hη]; ring)
  rw [← he]
  exact (septic_coeff hμ _ _ _).cSweep.diagram ⟨by positivity,_,hc⟩

end Rotor.Drift.Seventh
end
