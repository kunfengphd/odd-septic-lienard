import DoubleUnique
import MomentChart
import MMoment
import DTheorem

/-! Appendix D2. The derivative is independent of the choice of local
analytic continuation of the stationary-zero equations. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.MGrad
open OddOrbit DGlobal

variable {μ : Model} {t : ℝ} {j : ℕ} {C T : ℝ → ℝ}

theorem Germ.tendsto (h : Germ μ t j C T) :
    Tendsto (fun w => ((w,C w),T w)) (𝓝 0) (𝓝 ((0,μ.c),t)) := by
  rw [← h.base,← h.peak]
  exact (continuousAt_id.prodMk h.smooth.continuousAt).prodMk h.height.continuousAt

theorem Germ.unique (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : critical μ t)
    {C' T' : ℝ → ℝ} (g : Germ μ t j C T) (g' : Germ μ t j C' T') :
    C =ᶠ[𝓝 0] C' ∧ T =ᶠ[𝓝 0] T' := by
  obtain ⟨hb,h₂,_⟩ := OddRotate.nondegenerate h hc hp.1 hp.2.1 hp.2.2
  have he := zero_height hp.1 j
  have ha : ContDiffAt ℝ ω (fieldE μ j) ((0,μ.c),t) :=
    (VarFlow.energy_analytic _ _ (beam_live hp.1 j)).contDiffAt.comp
      (f := params μ) _ (by unfold params; fun_prop)
  obtain ⟨B,Z,hu⟩ := DoubleChart.local_unique ha
    (he.eq_of_nhds.trans hp.2.1) (he.deriv_eq.trans hp.2.2)
    (he.deriv.deriv_eq.trans_ne h₂) ((zero_linear hp.1 j).deriv_eq.trans_ne hb.ne')
  have matchG {A U : ℝ → ℝ} (hg : Germ μ t j A U) :
      ∀ᶠ w in 𝓝 (0:ℝ), B w = A w ∧ Z w = U w := by
    filter_upwards [hg.tendsto.eventually hu,hg.stationary] with w hw hs using hw.mp hs.2
  have hh := (matchG g).and (matchG g')
  exact ⟨hh.mono fun _ e => e.1.1.symm.trans e.2.1,
    hh.mono fun _ e => e.1.2.symm.trans e.2.2⟩

theorem constraints (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : critical μ t) :
    MMoment.Conclusions (2*t) (moments μ t) ∧
    (∀ j, ∃ C T, Germ μ t j C T) ∧
    (∀ j C T, Germ μ t j C T → moments μ t j = -deriv C 0 / (2*(j:ℝ)+1)) := by
  have hg := germ_slope h hc hp.1 hp.2.1 hp.2.2
  refine ⟨(arc hp.1).positive.conclusions,fun j => ?_,fun j C T g => ?_⟩
  · obtain ⟨A,U,hA,_⟩ := hg j
    exact ⟨A,U,hA⟩
  · obtain ⟨A,U,hA,he⟩ := hg j
    rw [(Germ.unique h hc hp g hA).1.deriv_eq]
    exact he

/-- Full moment constraints at the unique positive fold.
The coefficient direction j means adding w x^(2j+1) to the primitive. -/
theorem appendix_D2 (h : coeff μ) {c : ℝ} (hf : Fold (OddRotate.vary μ) c) :
    let M := OddRotate.vary μ c
    ∃ t, critical M t ∧ MMoment.Conclusions (2*t) (moments M t) ∧
      (∀ j, ∃ C T, Germ M t j C T) ∧
      (∀ j C T, Germ M t j C T → moments M t j = -deriv C 0 / (2*(j:ℝ)+1)) := by
  obtain ⟨t,ht⟩ := hf.2
  exact ⟨t,ht,constraints (μ := OddRotate.vary μ c) h.adm hf.1.le ht⟩

end Rotor.MGrad
end
