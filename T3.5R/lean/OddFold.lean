import OddRotateEnd
import OddRotateFlow
import OddRotateSign
import OddCycles

/-! The linear coefficient as a transverse unfolding parameter.
A zero of the energy displacement is locally an analytic graph in
the height variable. At a stationary zero in the nonnegative regime
both nondegeneracy conditions follow from the original parameters. -/
open Set Filter Rotor.AnalyticFlow T35.SchwarzGlobal
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

variable {μ : Model} {t : ℝ}

theorem W_sign (hp : live μ t) : 0 < W μ t (L μ t) ∧ W μ t (R μ t) < 0 := by
  have e := hp.excursion
  have hc : Continuous (slope μ) := by
    have ht := (OddJet.smooth_T μ.tail).continuous
    unfold slope polynomial OddJet.P
    fun_prop
  have hx : ContinuousOn (fun j => Xp μ j t) (Icc (L μ t) (R μ t)) :=
    fun _ hj => (hp.ode hj).dx.continuousAt.continuousWithinAt
  exact split_sign (f := fun j => -slope μ (Xp μ j t)) e.left e.right μ.positive e.positive
    (hc.comp_continuousOn hx).neg (W_turn μ t) (fun _ hj => determinant hp hj)

theorem transverse (hp : live μ t) : 0 < deriv (gap μ t) μ.c := by
  rw [(end_gap hp).deriv]
  exact sub_pos.mpr ((W_sign hp).2.trans (W_sign hp).1)

theorem monotone {I : Set ℝ} (hi : I.OrdConnected)
    (h : ∀ c ∈ I, live (vary μ c) t) : StrictMonoOn (gap μ t) I := by
  apply strictMonoOn_of_deriv_pos hi.convex
  · exact fun c hc => (end_gap (h c hc)).continuousAt.continuousWithinAt
  · exact fun c hc => transverse (h c (interior_subset hc))

def surface (μ : Model) (c t : ℝ) := gap μ t c

theorem joint (hp : live μ t) : ContDiffAt ℝ ω (Function.uncurry (surface μ)) (μ.c,t) := by
  let F := fun p : ℝ × ℝ => ((μ.ε,μ.a,μ.b,p.1),p.2)
  have hc : ContDiffAt ℝ ω F (μ.c,t) := by unfold F; fun_prop
  exact ContDiffAt.comp (g := energy μ.tail) (f := F) (μ.c,t)
    (energy_analytic μ.tail (knobs μ,t) hp).contDiffAt hc

theorem local_graph (hp : live μ t) (hz : E μ t = 0) :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C t ∧ C t = μ.c ∧
      deriv (E μ) t = -(deriv (gap μ t) μ.c) * deriv C t ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (μ.c,t), live (vary μ p.1) p.2 ∧
        (E (vary μ p.1) p.2 = 0 ↔ C p.2 = p.1) := by
  let φ := fun _ : ℝ => deriv (gap μ t) μ.c + μ.c
  have hd : HasDerivAt (fun c => surface μ c t) (φ 0 - μ.c) μ.c := by
    rw [show φ 0 - μ.c = deriv (gap μ t) μ.c by simp [φ]]
    exact (end_gap hp).differentiableAt.hasDerivAt
  have hn : φ 0 - μ.c ≠ 0 := by simpa [φ] using (transverse hp).ne'
  obtain ⟨Y,he,hy,hs,hu⟩ := Septic.Inverse.exists_branch (u := surface μ) (φ := φ)
    (n := ω) (by simp) (joint hp) (show surface μ μ.c t = 0 from hz) hd hn
  have hC : AnalyticAt ℝ (Y 0) t :=
    (hy.comp (f := fun s => ((0:ℝ),s)) t (contDiffAt_const.prodMk contDiffAt_id)).analyticAt
  refine ⟨Y 0,hC,he,?_,?_⟩
  · have h₁ : DifferentiableAt ℝ (Function.uncurry (surface μ)) (Y 0 t,t) := by
      rw [he]
      exact (joint hp).analyticAt.differentiableAt
    have h₂ : HasDerivAt (fun c => surface μ c t) (φ 0 - Y 0 t) (Y 0 t) := by
      rw [he]
      exact hd
    have hc := Septic.Inverse.peak_product hs h₁ hC.differentiableAt h₂
    rw [he,show μ.c - φ 0 = -(deriv (gap μ t) μ.c) by unfold φ; ring] at hc
    exact hc
  · have hg : ContinuousAt (fun p : ℝ × ℝ => (((0:ℝ),p.2),p.1)) (μ.c,t) := by fun_prop
    have hf : ContinuousAt (fun p : ℝ × ℝ => ((μ.ε,μ.a,μ.b,p.1),p.2)) (μ.c,t) := by fun_prop
    have hq : ∀ᶠ p : ℝ × ℝ in 𝓝 (μ.c,t), live (vary μ p.1) p.2 :=
      hf.eventually ((domain_open μ.tail).mem_nhds hp)
    exact hq.and (hg.eventually hu)

theorem nondegenerate (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    0 < deriv (gap μ t) μ.c ∧ deriv (deriv (E μ)) t ≠ 0 ∧
    analyticOrderAt (E μ) t = 2 := by
  have hh : (marks (E μ) {s | live μ s}).encard ≤ 2 := nonnegative_bound h.1 h.2 hc
  have h₂ : deriv (deriv (E μ)) t ≠ 0 := by
    intro he
    let ι := fun j : Fin 3 => toLex (t,j.val)
    have hw : 3 ≤ weight (E μ) t := by
      unfold weight
      rw [ite_eq_left hz,ite_eq_left hd,ite_eq_left he]
      split <;> decide
    have hm : MapsTo ι univ (marks (E μ) {s | live μ s}) :=
      fun j _ => ⟨hp,j.isLt.trans_le hw⟩
    have hi : InjOn ι univ := by
      intro i _ j _ e
      exact Fin.ext (congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) e)
    have bad := (encard_le_encard_of_injOn hm hi).trans hh
    norm_num [ENat.card_eq_coe_fintype_card] at bad
  refine ⟨transverse hp,h₂,?_⟩
  rw [order_weight hp.energy_analytic (I := {s | live μ s}) hp (hh.trans (by norm_num))]
  simp [weight,hz,hd,h₂]

end Rotor.OddRotate
end
