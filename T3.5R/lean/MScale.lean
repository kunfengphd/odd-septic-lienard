import MScaleSize
import MCorrectionPhysical

/-! Every active physical septic model at small effective strength has
compact coordinates. The transfer back to the physical ODE also applies
at zero linear coefficient. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.Joint
open OddOrbit OddRotate OddSharp WLead DGlobal

structure Scale (μ : Model) (α p η : ℝ) : Prop where
  alpha : 0 < α
  positive : 0 < p
  below : p < 1
  coordinateA : p*μ.a/α = Drift.Compact.a p
  coordinateB : p*μ.b/α^2 = Drift.Compact.b p
  strength : η = μ.ε*α^3/p
  normalized : η = μ.ε*M μ.a μ.b^3*p^2/D₀ p^3
  small : η ≤ 64*μ.ε*M μ.a μ.b^3
  nonzero : 0 < η
  minimum : average μ.a μ.b α < 0 ∧ deriv (average μ.a μ.b) α = 0 ∧
    ∀ x : ℝ, 0 ≤ x → x ≠ α → average μ.a μ.b α < average μ.a μ.b x
  intercept : -p*average μ.a μ.b α/α^3 = Drift.Compact.c p

variable {μ : Model} {α p η b c z : ℝ}

theorem scale_of_domain (h : openDomain μ.a μ.b) : ∃ α p η, Scale μ α p η := by
  obtain ⟨x,hx,ht,hs⟩ := positive_critical h
  obtain ⟨w,hw,hu,hA,hB,hC⟩ := normalized_coordinates hx ht hs
  obtain ⟨he,hk⟩ := effective hx hw hu.le hA hB μ.positive
  have hp := μ.positive
  exact ⟨x,w,μ.ε*x^3/w,hx,hw,hu,hA,hB,rfl,he,hk,by positivity,
    averaged_minimum hx ht hs,hC⟩

theorem active_domain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : Model, μ.tail = [(3,1)] →
      (∃ C, Fold (vary μ) C) → μ.ε * M μ.a μ.b ^ 3 < δ → openDomain μ.a μ.b := by
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp Drift.Seventh.weak_domain)
  refine ⟨δ,hd,?_⟩
  intro μ hμ hf he
  rcases le_or_gt 0 μ.a with ha|ha
  · have hm : coeff μ := septic_coeff hμ 0 0 0
    have hb := ((Bstar_spec hm μ.a).exactDomain μ.b).mp hf
    rw [Bstar_right hm ha] at hb
    exact Or.inl ⟨ha,hb⟩
  have ht : 0 < -4*μ.a/7 := by linarith
  have ht' : -4*μ.a/7 ≤ M μ.a μ.b := by
    exact le_trans (by linarith [neg_le_abs μ.a] : -4*μ.a/7 ≤ |μ.a|) (le_max_left _ _)
  have hp := mul_pos μ.positive (pow_pos ht 3)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 3) μ.positive.le
  have hh : dist (μ.ε*(-4*μ.a/7)^3) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
    exact hv.trans_lt he
  have hb := h hh hp μ hμ ha rfl hf
  exact Or.inr ⟨ha,hb.1.trans hb.2⟩

theorem compact_scale :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : Model, μ.tail = [(3,1)] →
      (∃ C, Fold (vary μ) C) → μ.ε * M μ.a μ.b ^ 3 < δ → ∃ α p η, Scale μ α p η := by
  obtain ⟨δ,hd,h⟩ := active_domain
  exact ⟨δ,hd,fun μ hm hf he => scale_of_domain (h μ hm hf he)⟩

theorem physical (hμ : μ.tail = [(3,1)]) (hα : 0 < α) (hp : 0 < p)
    (hη : η = μ.ε*α^3/p) (hs : Stationary p η (p*μ.a/α) b c z) :
    critical (adjust μ μ.a (α^2*b/p) (α^3*c/p)) (α*z/2) := by
  apply hs.physical hμ hα
  all_goals rw [hη]; field_simp

theorem Scale.physical (h : Scale μ α p η) (hμ : μ.tail = [(3,1)])
    (hs : Stationary p η (Drift.Compact.a p) (Drift.Compact.b p) c z) :
    critical (vary μ (α^3*c/p)) (α*z/2) := by
  rw [← h.coordinateA,← h.coordinateB] at hs
  have hc := Joint.physical hμ h.alpha h.positive h.strength hs
  have hα := h.alpha
  have hp := h.positive
  rw [show α^2*(p*μ.b/α^2)/p = μ.b by field_simp] at hc
  exact hc

end Rotor.Joint
end
