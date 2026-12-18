import MMomentBranch
import WNormalize
import WLeadABC

/-! Analytic realization of the three interpolating heights in the
original system, at the prescribed positive damping strength. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit

def abcParameters (μ : Model) (n : ℕ) (d a b c : ℝ) (p : ℝ × ℝ) : ℝ × Spec :=
  (μ.ε*d*p.1^n,p.1,a,b,c,p.2)

def abcChart (μ : Model) (n : ℕ) (d a b c : ℝ) :=
  H (scaled μ.tail n d) ∘ abcParameters μ n d a b c

variable {μ : Model} {n : ℕ} {d a b c z : ℝ}

theorem abc_smooth (μ : Model) (hn : 3 ≤ n) (d a b c : ℝ) (hz : 0 < z) :
    ContDiffAt ℝ ω (abcChart μ n d a b c) (0,z) := by
  have hp : ContDiffAt ℝ ω (abcParameters μ n d a b c) (0,z) := by
    unfold abcParameters
    fun_prop
  apply ContDiffAt.comp (g := H (scaled μ.tail n d)) (f := abcParameters μ n d a b c)
    (0,z) _ hp
  simp only [abcParameters,zero_pow (by omega : n ≠ 0),mul_zero]
  exact (H_analytic _ 0 a b c hz).contDiffAt

theorem abc_limit (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) (a b c : ℝ)
    (z : ℝ) (hz : 0 < z) :
    abcChart μ n d a b c (0,z) = abcEnergy n a b c z := by
  simp only [abcChart,Function.comp_apply,abcParameters,zero_pow (by omega : n ≠ 0),mul_zero,
    H_zero]
  exact (energy_lead_abc _ n (high_scaled_zero hd hl hs) a b c hz).deriv

theorem abc_factor (μ : Model) (n : ℕ) (d a b c ρ z : ℝ) (hz : 0 < z) :
    scaledE μ n d ρ a b c z = μ.ε*d*ρ^n * abcChart μ n d a b c (ρ,z) :=
  H_factor _ _ _ _ _ _ hz

theorem abc_branches (h : Admissible μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) :
    ThreeBranches μ n d (abcA n) (abcB n) (abcC n) := by
  apply branch_combine h
  intro z hz
  have hp : 0 < z := by rcases hz with rfl|rfl|rfl <;> norm_num
  exact branch_lift hn hd hl hp (abc_smooth μ hn d _ _ _ hp) (abc_limit hn hd hl hs _ _ _)
    (abc_factor μ n d _ _ _) (abc_at_nodes hn z hz)

theorem analytic_three (h : Admissible μ) (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) :
    ∃ a b c : ℝ, a < 0 ∧ 0 < b ∧ c < 0 ∧ ThreeBranches μ n d a b c :=
  ⟨abcA n,abcB n,abcC n,(abc_signs hn).1,(abc_signs hn).2.1,(abc_signs hn).2.2,
    abc_branches h hn hd hl hs⟩

end Rotor.WLead
