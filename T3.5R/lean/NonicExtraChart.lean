import NonicExtraFlight
import NonicExtraLaw
import WLeadEven
import MCorrection
import EdgeNineResult

/-! Analytic stationary branch for the ninth-degree boundary at c = 0.
The two first hits in physical time determine the normalized gap. -/
open Filter Set Real intervalIntegral
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Ninth.Chart
open VarFlow WLead

def l : VarFlow.Tail := [(4,1,0)]
def a : ℝ := -(189/80)
def b : ℝ := 21/16
def k : ℝ := -(1230957/1677721600)
def arg (p : DoubleChart.Args) : ℝ × Spec := (p.1.1,1,a,p.1.2,0,p.2)
def point (η v z : ℝ) : VarFlow.Data := ((1,η,a,v,0),z/2)
def g (p : DoubleChart.Args) := H l (arg p) / (π*p.2/2)
def G (v z : ℝ) := 3/4*v*z + 5/8*a*z^2 + 63/128*z^4
def orbit : Drift.FlightLaw.Shot := ⟨l,1,a,b,0⟩

theorem fixed_peak :
    Tendsto (fun η => g ((η,b),1)/η^2) (𝓝[≠] 0) (𝓝 (-Drift.Ninth.C)) := by
  have eq : orbit.force = Drift.Ninth.F := by
    funext x
    norm_num [orbit,Drift.FlightLaw.Shot.force,high,l,a,b,Drift.Ninth.F]
    ring
  have h := Drift.Ninth.direct
  rw [← eq] at h
  exact Drift.FlightLaw.drift_limit (D := orbit) h

theorem averaged (v : ℝ) {z : ℝ} (hz : 0 < z) : g ((0,v),z) = G v z := by
  let U (j : ℕ) (t : ℝ) := wave z t ^ 2 * wave z t ^ (2*j)
  have hu (j : ℕ) : Continuous (U j) := by unfold U wave; fun_prop
  have hm (j : ℕ) : (∫ t in -(π/2)..π/2, U j t) = π/2 * z * lam j * z^j := by
    unfold U wave
    rw [harmonic_moment j,Real.sq_sqrt hz.le]
  have e (t : ℝ) : powerLoss l (1,0,a,v,0) (wave z t) =
      U 4 t + a * U 2 t + v * U 1 t := by
    simp only [powerLoss,high,l,U]
    ring
  have he : (∫ t in -(π/2)..π/2, powerLoss l (1,0,a,v,0) (wave z t)) =
      G v z * (π*z/2) := by
    simp only [e]
    rw [integral_add,integral_add,integral_const_mul,integral_const_mul,hm,hm,hm,
      lam_one,lam_two,lam_four]
    · unfold G
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  change H l (0,1,a,v,0,z)/(π*z/2) = G v z
  rw [H_zero,(energy_derivative l 1 a v 0 hz).deriv,he]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem G_z (v : ℝ) :
    deriv (G v) = fun z => 3/4*v + (5/4)*a*z + (63/32)*z^3 := by
  funext z
  have h := hasDerivAt_id' z
  have h' := ((h.const_mul ((3:ℝ)/4*v)).add
    ((h.pow 2).const_mul ((5:ℝ)/8*a))).add ((h.pow 4).const_mul ((63:ℝ)/128))
  convert! h'.deriv using 1
  norm_num
  ring

theorem G_zz : deriv (deriv (G b)) 1 = 189/64 := by
  rw [G_z]
  have h := hasDerivAt_id' (1:ℝ)
  have h' := ((h.const_mul ((5:ℝ)/4*a)).const_add (3/4*b)).add
    ((h.pow 3).const_mul ((63:ℝ)/32))
  exact h'.deriv.trans (by norm_num [a])

theorem center :
    g ((0,b),1) = 0 ∧
    deriv (fun z => g ((0,b),z)) 1 = 0 ∧
    deriv (deriv (fun z => g ((0,b),z))) 1 ≠ 0 ∧
    deriv (fun v => g ((0,v),1)) b = 3/4 := by
  have h : (fun z => g ((0,b),z)) =ᶠ[𝓝 1] G b :=
    (eventually_gt_nhds (one_pos : (0:ℝ) < 1)).mono fun _ hz => averaged b hz
  have hm : (fun v => g ((0,v),1)) = fun v => G v 1 := funext fun v => averaged v one_pos
  refine ⟨h.self_of_nhds.trans ?_,h.deriv_eq.trans ?_,
    h.deriv.deriv_eq.trans_ne (G_zz.trans_ne (by norm_num)),?_⟩
  · norm_num [G,a,b]
  · rw [G_z]
    norm_num [a,b]
  · rw [hm]
    exact (((((hasDerivAt_id' b).const_mul (3/4)).mul_const 1).add_const (5/8*a*1^2)).add_const
      (63/128*1^4)).deriv.trans (by norm_num)

theorem smooth : ContDiffAt ℝ ω g ((0,b),1) := by
  have ha : ContDiffAt ℝ ω arg ((0,b),1) := by unfold arg; fun_prop
  have hh : ContDiffAt ℝ ω (H l) (arg ((0,b),1)) :=
    (H_analytic l 1 a b 0 one_pos).contDiffAt
  exact (hh.comp (f := arg) _ ha).div (by fun_prop) (by dsimp; positivity)

theorem nearby : ∀ᶠ p : DoubleChart.Args in 𝓝 ((0,b),1),
    0 < p.2 ∧ point p.1.1 p.1.2 p.2 ∈ domain l := by
  have hc : ContinuousAt (fun p : DoubleChart.Args => point p.1.1 p.1.2 p.2) ((0,b),1) := by
    unfold point; fun_prop
  exact (continuousAt_snd.eventually (eventually_gt_nhds one_pos)).and
    (hc.eventually ((domain_open l).mem_nhds (domain_zero l 1 a b 0 one_pos)))

theorem factored (η v : ℝ) {z : ℝ} (hz : 0 < z) :
    energy l (point η v z) = η * (π*z/2) * g ((η,v),z) := by
  change energy l ((1,η,a,v,0),z/2) = η * (π*z/2) * (H l (η,1,a,v,0,z)/(π*z/2))
  rw [H_factor _ _ _ _ _ _ hz,mul_assoc]
  exact congrArg (η * ·) (mul_div_cancel₀ _ (by positivity : π*z/2 ≠ 0)).symm

theorem symmetry : ∀ᶠ p in 𝓝 ((0,b),1), g (mirror p) = g p := by
  filter_upwards [nearby] with p hp
  rcases p with ⟨⟨η,v⟩,z⟩
  change g ((-η,v),z) = g ((η,v),z)
  by_cases h : η = 0
  · simp [h]
  have hz : 0 < z := hp.1
  have E : energy l (point (-η) v z) = -energy l (point η v z) := (energy_odd hp.2).2
  rw [factored _ _ hz,factored _ _ hz,neg_mul,neg_mul,neg_inj] at E
  exact mul_left_cancel₀ (mul_ne_zero h (by positivity)) E

theorem reflected {B Z : ℝ → ℝ}
    (hg : Tendsto (fun t => ((t,B t),Z t)) (𝓝 0) (𝓝 ((0,b),1)))
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), g ((t,B t),Z t) = 0 ∧
        deriv (fun u => g ((t,B t),u)) (Z t) = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), B (-t) = B t ∧ Z (-t) = Z t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center
  obtain ⟨U,V,hu⟩ := DoubleChart.local_unique smooth h₁ h₂ h₃ (h₄.trans_ne (by norm_num))
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0:ℝ))
  have hm : Tendsto (mirror ∘ fun t => ((t,B t),Z t)) (𝓝 0) (𝓝 ((0,b),1)) := by
    have hc : Continuous mirror := by unfold mirror; fun_prop
    simpa only [mirror,neg_zero] using (hc.tendsto ((0,b),1)).comp hg
  filter_upwards [hn.eventually eq,eq,(hg.comp hn).eventually hu,hm.eventually hu,
    hg.eventually symmetry.eventually_nhds] with t en ep kn kp he
  have hr : (fun u => g ((-t,B t),u)) =ᶠ[𝓝 (Z t)]
      fun u => g ((t,B t),u) :=
    (show ContinuousAt (fun u => ((t,B t),u)) (Z t) by fun_prop).eventually he
  have e₁ : U (-t) = B (-t) ∧ V (-t) = Z (-t) := kn.mp en
  have e₂ : U (-t) = B t ∧ V (-t) = Z t :=
    kp.mp ⟨he.self_of_nhds.trans ep.1,hr.deriv_eq.trans ep.2⟩
  exact ⟨e₁.1.symm.trans e₂.1,e₁.2.symm.trans e₂.2⟩

/-- Real flights in the scaled system satisfy both stationary-zero equations. -/
def Stationary (η v z : ℝ) : Prop :=
  point η v z ∈ domain l ∧ energy l (point η v z) = 0 ∧
  deriv (fun u => energy l (point η v u)) z = 0

theorem branch :
    ∃ B Z R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      0 < B η ∧ B η < b ∧ B η = b + k*η^2 + η^4*R η ∧ Stationary η (B η) (Z η) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center
  have hv := h₄.trans_ne (by norm_num : (3:ℝ)/4 ≠ 0)
  obtain ⟨B,Z,hB,hZ,ha,hc,_,eq⟩ := DoubleChart.branch smooth h₁ h₂ h₃ hv
  have hg : Tendsto (fun t => ((t,B t),Z t)) (𝓝 0) (𝓝 ((0,b),1)) := by
    rw [← hB,← hZ]
    exact ((continuousAt_id.prodMk ha.continuousAt).prodMk hc.continuousAt).tendsto
  obtain ⟨R,hR,hr⟩ := Correction.shift smooth h₂ hv hB hZ ha hc (reflected hg eq)
    (eq.mono fun _ h => h.1) fixed_peak
  rw [neg_neg,h₄,show Drift.Ninth.C / (3/4) = k by norm_num [Drift.Ninth.C,k]] at hr
  have hpos := ha.continuousAt.eventually (eventually_gt_nhds
    (show 0 < B 0 by rw [hB]; norm_num [b]))
  have hr' := hR.continuousAt
  have hneg : ContinuousAt (fun η => k+η^2*R η) 0 := by fun_prop
  have hsmall := hneg.eventually (eventually_lt_nhds
    (show k+0^2*R 0 < 0 by norm_num [k]))
  refine ⟨B,Z,R,hR,?_⟩
  filter_upwards [nhdsWithin_le_nhds eq,nhdsWithin_le_nhds hpos,
    nhdsWithin_le_nhds hsmall,nhdsWithin_le_nhds hr,nhdsWithin_le_nhds (hg.eventually nearby),
    nhdsWithin_le_nhds (hg.eventually smooth.analyticAt.eventually_analyticAt),
    self_mem_nhdsWithin] with η hs hp hn hd hu hj (hη : 0 < η)
  have hl : B η < b := by
    have he := mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hn
    linarith
  have hz : 0 < Z η := hu.1
  refine ⟨hp,hl,hd,hu.2,by rw [factored _ _ hz,hs.1,mul_zero],?_⟩
  have hf : DifferentiableAt ℝ (fun u => g ((η,B η),u)) (Z η) :=
    hj.differentiableAt.comp (f := fun u => ((η,B η),u)) _ (by fun_prop)
  have he : (fun u => energy l (point η (B η) u)) =ᶠ[𝓝 (Z η)]
      fun u => η*(π*u/2) * g ((η,B η),u) :=
    (eventually_gt_nhds hz).mono fun _ hx => factored _ _ hx
  have hq : DifferentiableAt ℝ (fun u : ℝ => η*(π*u/2)) (Z η) := by fun_prop
  rw [((hq.hasDerivAt.mul hf.hasDerivAt).congr_of_eventuallyEq he).deriv]
  simp [hs.1,hs.2]

end Rotor.Ninth.Chart
end
