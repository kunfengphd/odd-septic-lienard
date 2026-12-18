import MMomentThree
import WLeadScale
import WLeadOrbit
import SharpOddAttain
import DoubleChart

/-! A simple zero on the harmonic section gives an analytic normalized
height. Positive dilations recover a zero of the original energy at
ρz(ρ)/2. Three such zeros exhaust the global multiplicity bound. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit

def PeakZero (μ : Model) (n : ℕ) (d a b c ρ z : ℝ) :=
  live (physical μ n d ρ a b c) (ρ*z/2) ∧ E (physical μ n d ρ a b c) (ρ*z/2) = 0

def ThreeBranches (μ : Model) (n : ℕ) (d a b c : ℝ) : Prop :=
  ∃ f g k : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ AnalyticAt ℝ k 0 ∧
    f 0 = 1 ∧ g 0 = 2 ∧ k 0 = 3 ∧
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < f ρ ∧ f ρ < g ρ ∧ g ρ < k ρ ∧ k ρ < 4 ∧
      PeakZero μ n d a b c ρ (f ρ) ∧ PeakZero μ n d a b c ρ (g ρ) ∧
      PeakZero μ n d a b c ρ (k ρ) ∧ OddSharp.Realizes (physical μ n d ρ a b c) (2*ρ)

variable {μ : Model} {n : ℕ} {d a b c z : ℝ}

theorem origin_domain (μ : Model) (hn : 3 ≤ n) (d a b c : ℝ) (hz : 0 < z) :
    scaledLive μ n d 0 a b c z := by
  unfold scaledLive
  rw [zero_pow (by omega : n ≠ 0),mul_zero]
  exact domain_zero _ 0 a b c hz

theorem branch_lift (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hz : 0 < z) {G : ℝ × ℝ → ℝ} (ha : ContDiffAt ℝ ω G (0,z))
    (first : ∀ y > 0, G (0,y) = abcEnergy n a b c y)
    (factor : ∀ ρ y : ℝ, 0 < y → scaledE μ n d ρ a b c y = μ.ε*d*ρ^n * G (ρ,y))
    (simple : abcEnergy n a b c z = 0 ∧ deriv (abcEnergy n a b c) z ≠ 0) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = z ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), PeakZero μ n d a b c ρ (f ρ) := by
  have he : (fun s => G (0,s)) =ᶠ[𝓝 z] abcEnergy n a b c :=
    (eventually_mem_set.mpr (Ioi_mem_nhds hz)).mono first
  have hD : deriv (fun s => G (0,s)) z ≠ 0 := he.deriv_eq.symm ▸ simple.2
  obtain ⟨f,hf,ha',hg⟩ := DoubleChart.solve ha ((first _ hz).trans simple.1) hD
  have hf' := ha'.continuousAt
  have ht : Tendsto (fun ρ => (ρ,f ρ)) (𝓝 0) (𝓝 (0,z)) := by
    rw [← hf]
    exact continuousAt_id.prodMk hf'
  have hg' := ht.eventually hg
  have hp : ∀ᶠ ρ in 𝓝 (0:ℝ), 0 < f ρ :=
    hf'.eventually (lt_mem_nhds (by rwa [hf] : 0 < f 0))
  have hc : ContinuousAt (fun ρ : ℝ => ((ρ,μ.ε*d*ρ^n,a,b,c),f ρ/2)) 0 := by fun_prop
  have h₀ : scaledLive μ n d 0 a b c (f 0) := by rw [hf]; exact origin_domain μ hn d a b c hz
  have hnear : ∀ᶠ ρ in 𝓝 (0:ℝ), scaledLive μ n d ρ a b c (f ρ) :=
    hc.eventually ((VarFlow.domain_open _).mem_nhds h₀)
  refine ⟨f,ha'.analyticAt,hf,?_⟩
  filter_upwards [nhdsWithin_le_nhds hg',nhdsWithin_le_nhds hp,
    nhdsWithin_le_nhds hnear,self_mem_nhdsWithin] with ρ e he' hdom (hρ : 0 < ρ)
  obtain ⟨live',eq⟩ := scale_energy hn hd hl hρ hdom
  refine ⟨live',?_⟩
  have heq : G (ρ,f ρ) = 0 := e.mpr rfl
  rw [eq,factor _ _ he',heq,mul_zero,mul_zero]

theorem branch_combine (h : Admissible μ)
    (hsol : ∀ z : ℝ, (z = 1 ∨ z = 2 ∨ z = 3) →
      ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = z ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), PeakZero μ n d a b c ρ (f ρ)) : ThreeBranches μ n d a b c := by
  obtain ⟨f,hf,fe,h₁⟩ := hsol 1 (Or.inl rfl)
  obtain ⟨g,hg,ge,h₂⟩ := hsol 2 (Or.inr (Or.inl rfl))
  obtain ⟨k,hk,ke,h₃⟩ := hsol 3 (Or.inr (Or.inr rfl))
  have hf' := hf.continuousAt
  have hg' := hg.continuousAt
  have hk' := hk.continuousAt
  have low : ∀ᶠ ρ in 𝓝 (0:ℝ), 0 < f ρ :=
    hf'.eventually (lt_mem_nhds (by rw [fe]; norm_num : 0 < f 0))
  have mid := hf'.tendsto.eventually_lt hg'.tendsto (by rw [fe,ge]; norm_num)
  have hi := hg'.tendsto.eventually_lt hk'.tendsto (by rw [ge,ke]; norm_num)
  have last : ∀ᶠ ρ in 𝓝 (0:ℝ), k ρ < 4 :=
    hk'.eventually (gt_mem_nhds (by rw [ke]; norm_num : k 0 < 4))
  refine ⟨f,g,k,hf,hg,hk,fe,ge,ke,?_⟩
  filter_upwards [h₁,h₂,h₃,nhdsWithin_le_nhds low,nhdsWithin_le_nhds mid,
    nhdsWithin_le_nhds hi,nhdsWithin_le_nhds last,self_mem_nhdsWithin]
    with ρ hfρ hgρ hkρ lf fg gk ku (hρ : 0 < ρ)
  refine ⟨lf,fg,gk,ku,hfρ,hgρ,hkρ,?_⟩
  apply OddSharp.realize_of_three (μ := physical μ n d ρ a b c) h _ _ _ _
    hfρ.1 hfρ.2 hgρ.1 hgρ.2 hkρ.1 hkρ.2
  · exact div_pos (mul_pos hρ lf) two_pos
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left fg hρ) two_pos
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left gk hρ) two_pos
  linarith only [mul_lt_mul_of_pos_left ku hρ]

end Rotor.WLead
