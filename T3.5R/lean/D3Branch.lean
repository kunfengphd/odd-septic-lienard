import WNormalize
import WLeadLimit
import MMomentLead
import DoubleChart
import D3Threshold

/-! The weak-damping germ is obtained from the two physical first hits. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit

def arguments (μ : Model) (n : ℕ) (d : ℝ) (p : DoubleChart.Args) : ℝ × Spec :=
  (μ.ε*d*p.1.1^n,p.1.1,-1,p.1.2,0,p.2)

def weakSection (μ : Model) (n : ℕ) (d : ℝ) (p : DoubleChart.Args) :=
  H (scaled μ.tail n d) (arguments μ n d p)

variable {μ : Model} {n : ℕ} {d z ρ β : ℝ}

theorem origin_args (μ : Model) (d : ℝ) (hn : 3 ≤ n) (β z : ℝ) :
    arguments μ n d ((0,β),z) = (0,0,-1,β,0,z) := by
  simp [arguments,zero_pow (show n ≠ 0 by omega)]

theorem weak_lead (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) (β : ℝ) (hz : 0 < z) :
    weakSection μ n d ((0,β),z) = F n β z := by
  rw [weakSection,origin_args μ d hn,H_zero]
  exact (energy_lead _ _ (high_scaled_zero hd hl hs) β hz).deriv

theorem origin_regular (μ : Model) (d : ℝ) (hn : 3 ≤ n) (β : ℝ) (hz : 0 < z) :
    ContDiffAt ℝ ω (weakSection μ n d) ((0,β),z) ∧
      ∀ᶠ p in 𝓝 (((0,β),z) : DoubleChart.Args), scaledLive μ n d p.1.1 (-1) p.1.2 0 p.2 := by
  have ha : ContDiffAt ℝ ω (arguments μ n d) ((0,β),z) := by unfold arguments; fun_prop
  constructor
  · exact ContDiffAt.comp (g := H (scaled μ.tail n d)) _ (by
      rw [origin_args μ d hn]; exact (H_analytic _ _ _ _ _ hz).contDiffAt) ha
  · have hc : ContinuousAt (chart ∘ arguments μ n d) ((0,β),z) := by
      unfold chart arguments Function.comp
      fun_prop
    apply hc.eventually (p := fun q => q ∈ VarFlow.domain (scaled μ.tail n d))
    apply (VarFlow.domain_open _).mem_nhds
    rw [Function.comp_apply,origin_args μ d hn]
    exact domain_zero _ _ _ _ _ hz

theorem scaled_stationary (hz : 0 < z)
    (he : weakSection μ n d ((ρ,β),z) = 0)
    (ht : deriv (fun s => weakSection μ n d ((ρ,β),s)) z = 0) :
    scaledE μ n d ρ (-1) β 0 z = 0 ∧ deriv (scaledE μ n d ρ (-1) β 0) z = 0 := by
  have hh : scaledE μ n d ρ (-1) β 0 =ᶠ[𝓝 z]
      fun s => (μ.ε*d*ρ^n) * weakSection μ n d ((ρ,β),s) := by
    filter_upwards [eventually_gt_nhds hz] with s hs
    exact H_factor _ _ _ _ _ _ hs
  exact ⟨hh.eq_of_nhds.trans (by rw [he,mul_zero]),
    hh.deriv_eq.trans (by rw [deriv_const_mul_field,ht,mul_zero])⟩

structure Profile (μ : Model) (n : ℕ) (d : ℝ) (B Z : ℝ → ℝ) : Prop where
  value : B 0 = kappa n
  height : Z 0 = zStar n
  smooth : AnalyticAt ℝ B 0
  height_smooth : AnalyticAt ℝ Z 0
  stationary : ∀ᶠ ρ in 𝓝 (0:ℝ),
    0 < B ρ ∧ 0 < Z ρ ∧ scaledLive μ n d ρ (-1) (B ρ) 0 (Z ρ) ∧
    weakSection μ n d ((ρ,B ρ),Z ρ) = 0 ∧
    deriv (fun z => weakSection μ n d ((ρ,B ρ),z)) (Z ρ) = 0
  response : deriv B 0 =
    -deriv (fun ρ => weakSection μ n d ((ρ,kappa n),zStar n)) 0 /
       deriv (fun b => F n b (zStar n)) (kappa n)

theorem continuation (hn : 3 ≤ n) (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) :
    ∃ B Z, Profile μ n d B Z := by
  obtain ⟨hz,hb,he,ht,htt,hβ⟩ := nondegenerate hn
  obtain ⟨ha,hu⟩ := origin_regular μ d hn (kappa n) hz
  have hg {s : ℝ} (b : ℝ) (hp : 0 < s) := weak_lead hn hd hl hs b hp
  have hz' : (fun s => weakSection μ n d ((0,kappa n),s)) =ᶠ[𝓝 (zStar n)] F n (kappa n) := by
    filter_upwards [eventually_gt_nhds hz] with s h using hg _ h
  have hb' : (fun b => weakSection μ n d ((0,b),zStar n)) =
      fun b => F n b (zStar n) := funext fun b => hg b hz
  obtain ⟨B,Z,hB,hZ,hBa,hZa,hm,hq⟩ := DoubleChart.branch ha
    ((hg _ hz).trans he) (hz'.deriv_eq.trans ht) (hz'.deriv.deriv_eq.trans_ne htt.ne')
    (by rw [hb']; exact hβ.ne')
  have hj : Tendsto (fun ρ => ((ρ,B ρ),Z ρ)) (𝓝 0) (𝓝 ((0,kappa n),zStar n)) := by
    rw [← hB,← hZ]
    exact (continuousAt_id.prodMk hBa.continuousAt).prodMk hZa.continuousAt
  refine ⟨B,Z,hB,hZ,hBa,hZa,?_,by rw [hb'] at hm; exact hm⟩
  filter_upwards [hBa.continuousAt.eventually (eventually_gt_nhds (hb.trans_eq hB.symm)),
    hZa.continuousAt.eventually (eventually_gt_nhds (hz.trans_eq hZ.symm)),
    hj.eventually hu,hq] with ρ h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

end Rotor.WLead
end
