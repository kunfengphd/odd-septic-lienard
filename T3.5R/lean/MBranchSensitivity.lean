import MBranchExpansion
import MomentChart
import MGradPositive

/-! The sensitivity of a simple peak to any odd monomial coefficient.
Local continuation uses only the live domain of the parameterized ODE.
Admissibility of the perturbed high-degree tail is not required. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.MBranch
open OddOrbit MGrad

def atPeak (μ : Model) (j : ℕ) (p : ℝ × ℝ) :=
  fieldE μ j ((p.1,μ.c),p.2)

structure Simple (μ : Model) (t : ℝ) (j : ℕ) (T : ℝ → ℝ) : Prop where
  base : T 0 = t
  regular : AnalyticAt ℝ T 0
  root : ∀ᶠ w in 𝓝 (0:ℝ), ((w,knobs μ),T w) ∈ VarFlow.domain (VarFlow.beam μ.tail j) ∧
    atPeak μ j (w,T w) = 0
  unique : ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), atPeak μ j p = 0 ↔ T p.1 = p.2
  slope : deriv T 0 = -deriv (fun w => atPeak μ j (w,t)) 0 / deriv (E μ) t
  orientation : deriv T 0 * deriv (E μ) t < 0

variable {μ : Model} {t : ℝ}

theorem simple (hp : live μ t) (hz : E μ t = 0) (hd : deriv (E μ) t ≠ 0) (j : ℕ) :
    ∃ T : ℝ → ℝ, Simple μ t j T := by
  let A := fun p : ℝ × ℝ => ((p.1,knobs μ),p.2)
  have hA : ContDiffAt ℝ ω A (0,t) := by unfold A; fun_prop
  have ha : ContDiffAt ℝ ω (atPeak μ j) (0,t) :=
    (VarFlow.energy_analytic _ _ (beam_live hp j)).contDiffAt.comp (f := A) _ hA
  have h0 : (fun s => atPeak μ j (0,s)) =ᶠ[𝓝 t] E μ := zero_height hp j
  have hx := h0.deriv_eq.trans_ne hd
  obtain ⟨T,hT,ht,hg⟩ := DoubleChart.solve ha (h0.eq_of_nhds.trans hz) hx
  have hm : Tendsto (fun w => (w,T w)) (𝓝 0) (𝓝 (0,t)) := by
    rw [← hT]
    exact (continuousAt_id.prodMk ht.continuousAt).tendsto
  have he : ∀ᶠ w in 𝓝 0, atPeak μ j (w,T w) = 0 := by
    filter_upwards [hm.eventually hg] with w hw using hw.mpr rfl
  have ds := DoubleChart.implicit_slope ha hx hT ht he
  rw [h0.deriv_eq] at ds
  refine ⟨T,hT,ht.analyticAt,?_,hg,ds,?_⟩
  · exact (hm.eventually (hA.continuousAt.eventually
      ((VarFlow.domain_open _).mem_nhds (beam_live hp j)))).and he
  rw [ds,div_mul_cancel₀ _ hd]
  exact neg_neg_of_pos (beam_transverse hp j)

theorem simple_pair {l r : ℝ} (hp : FullPair μ l r) (j : ℕ) :
    ∃ U V : ℝ → ℝ, Simple μ l j U ∧ Simple μ r j V ∧ 0 < deriv U 0 ∧ deriv V 0 < 0 := by
  obtain ⟨hl,hr,hz,hw,dl,dr,_⟩ := hp
  obtain ⟨U,hU⟩ := simple hl hz dl.ne j
  obtain ⟨V,hV⟩ := simple hr hw dr.ne' j
  refine ⟨U,V,hU,hV,?_,?_⟩
  · by_contra! hb
    exact hU.orientation.not_ge (mul_nonneg_of_nonpos_of_nonpos hb dl.le)
  by_contra! hb
  exact hV.orientation.not_ge (mul_nonneg hb dr.le)

end Rotor.MBranch
end
