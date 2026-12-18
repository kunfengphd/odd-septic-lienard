import DoubleChart
import MGradFormula
import OddFold
import MMomentWeighted

/-! The analytic germ of the double-zero system, including directions
that may leave the cone of admissible high coefficients. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.MGrad
open OddOrbit

def params (μ : Model) (p : DoubleChart.Args) : VarFlow.Data :=
  ((p.1.1,μ.ε,μ.a,μ.b,p.1.2),p.2)

def fieldE (μ : Model) (j : ℕ) (p : DoubleChart.Args) :=
  VarFlow.energy (VarFlow.beam μ.tail j) (params μ p)

structure Germ (μ : Model) (t : ℝ) (j : ℕ) (C T : ℝ → ℝ) : Prop where
  base : C 0 = μ.c
  peak : T 0 = t
  smooth : AnalyticAt ℝ C 0
  height : AnalyticAt ℝ T 0
  stationary : ∀ᶠ w in 𝓝 (0:ℝ),
    params μ ((w,C w),T w) ∈ VarFlow.domain (VarFlow.beam μ.tail j) ∧
    fieldE μ j ((w,C w),T w) = 0 ∧ deriv (fun s => fieldE μ j ((w,C w),s)) (T w) = 0

variable {μ : Model} {t : ℝ}

theorem beam_zero (μ : Model) (j : ℕ) (x : ℝ) :
    VarFlow.friction (VarFlow.beam μ.tail j) (0,knobs μ) x =
    AnalyticFlow.friction μ.tail (knobs μ) x := by
  simp [VarFlow.friction_beam]

theorem beam_live (hp : live μ t) (j : ℕ) :
    params μ ((0,μ.c),t) ∈ VarFlow.domain (VarFlow.beam μ.tail j) :=
  (VarFlow.same_domain (beam_zero μ j)).mpr hp

theorem zero_height (hp : live μ t) (j : ℕ) :
    (fun s => fieldE μ j ((0,μ.c),s)) =ᶠ[𝓝 t] E μ := by
  filter_upwards [(live_open μ).mem_nhds hp] with s hs
  exact VarFlow.same_energy (beam_zero μ j) hs

theorem zero_linear (hp : live μ t) (j : ℕ) :
    (fun v => fieldE μ j ((0,v),t)) =ᶠ[𝓝 μ.c] OddRotate.gap μ t := by
  filter_upwards [(OddRotate.analytic_data μ t).continuousAt.eventually
    ((AnalyticFlow.domain_open μ.tail).mem_nhds hp)] with c hc
  exact VarFlow.same_energy (beam_zero (OddRotate.vary μ c) j) hc

def moments (μ : Model) (t : ℝ) :=
  MMoment.data (L μ t) (R μ t) (weight μ t) (Z μ t)

theorem arc (hp : live μ t) :
    MMoment.ArcData (L μ t) (R μ t) (2*t) (weight μ t) (Z μ t) :=
  ⟨span hp,weight_cont hp,Z_cont hp,weight_pos hp,Z_bounds hp⟩

theorem germ_slope (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) (j : ℕ) :
    ∃ C T : ℝ → ℝ, Germ μ t j C T ∧ moments μ t j = -deriv C 0 / (2*(j:ℝ)+1) := by
  let p : DoubleChart.Args := ((0,μ.c),t)
  have hc' : ContDiffAt ℝ ω (params μ) p := by unfold params; fun_prop
  have ha : ContDiffAt ℝ ω (fieldE μ j) p :=
    (VarFlow.energy_analytic _ _ (beam_live hp j)).contDiffAt.comp p hc'
  obtain ⟨hb,h₂,_⟩ := OddRotate.nondegenerate h hc hp hz hd
  have he := zero_height hp j
  have hv := (zero_linear hp j).deriv_eq
  obtain ⟨C,T,hC,hT,haC,haT,hm,hq⟩ := DoubleChart.branch ha
    (he.eq_of_nhds.trans hz) (he.deriv_eq.trans hd)
    (he.deriv.deriv_eq.trans_ne h₂) (hv.trans_ne hb.ne')
  refine ⟨C,T,⟨hC,hT,haC,haT,?_⟩,?_⟩
  · have hh : Tendsto (fun w => ((w,C w),T w)) (𝓝 0) (𝓝 p) := by
      unfold p
      rw [← hC,← hT]
      exact (continuousAt_id.prodMk haC.continuousAt).prodMk haT.continuousAt
    exact (hh.eventually (hc'.continuousAt.eventually
      ((VarFlow.domain_open _).mem_nhds (beam_live hp j)))).and hq
  · have hi : deriv (fun w => fieldE μ j ((w,μ.c),t)) 0 =
        ∫ s in L μ t..R μ t, weight μ t s * Z μ t s ^ j := beam_integral hp hd j
    rw [hm,hv,c_integral hp hd,hi]
    simp only [moments,MMoment.data,neg_div,neg_neg]

end Rotor.MGrad
end
