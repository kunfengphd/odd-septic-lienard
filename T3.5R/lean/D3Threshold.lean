import DTheorem
import WLeadScale

/-! The global boundary as a function of the quintic coefficient. -/
open Filter
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit DGlobal

def Bstar (μ : Model) (a : ℝ) : ℝ :=
  Classical.epsilon (Frontier (OddSharp.adjust μ a 0 0))

variable {μ : Model} {a d ρ β z : ℝ} {n : ℕ}

theorem Bstar_spec (h : coeff μ) (a : ℝ) :
    Frontier (OddSharp.adjust μ a 0 0) (Bstar μ a) :=
  Classical.epsilon_spec (coeff.exists_frontier (μ := OddSharp.adjust μ a 0 0) h).exists

theorem Bstar_right (h : coeff μ) (ha : 0 ≤ a) : Bstar μ a = 0 :=
  (Bstar_spec h a).nonnegative ha

theorem identify (h : coeff μ) (ha : a < 0) (hb : 0 < β)
    (hc : critical (OddSharp.adjust μ a β 0) z) : Bstar μ a = β :=
  (((Bstar_spec h a).negative ha).2.2.unique β ⟨hb,z,hc⟩).symm

theorem scaled_frontier (h : coeff μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1) (hρ : 0 < ρ) (hβ : 0 < β)
    (hL : scaledLive μ n d ρ (-1) β 0 z)
    (he : scaledE μ n d ρ (-1) β 0 z = 0)
    (ht : deriv (scaledE μ n d ρ (-1) β 0) z = 0) :
    Bstar μ (-(d*ρ^(n-2))) = d*ρ^(n-2+1)*β := by
  obtain ⟨hp,he'⟩ := scale_energy hn hd hl hρ hL
  have hc : critical (physical μ n d ρ (-1) β 0) (ρ*z/2) :=
    ⟨hp,he'.trans (by rw [he,mul_zero]),scale_stationary hn hd hl hρ hL ht⟩
  apply identify (z := ρ*z/2) h (by exact neg_lt_zero.mpr (by positivity)) (by positivity)
  simpa only [physical,mul_neg_one,mul_zero,show n-1=n-2+1 by omega] using hc

end Rotor.WLead
end
