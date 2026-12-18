import OddRotateBase

/-! Differentiating the energy on either moving section. The variation of
the hitting time drops out because the ordinate is stationary on the axis. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddRotate
open OddOrbit AnalyticFlow

variable {μ : Model} {t j σ u : ℝ}

theorem end_ordinate (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t))
    (h : PhysicalHit μ.tail (z0 μ t) j u) (hs : 0 < σ*j) :
    HasDerivAt (fun c => endpoint μ.tail σ (data μ t c)) (deriv (y μ t j) μ.c) μ.c := by
  let τ := fun c => duration μ.tail σ (data μ t c)
  let N := Function.uncurry (y μ t)
  have he : τ μ.c = j := duration_eq (physical_iff.mp h).1 hs
  have ht : AnalyticAt ℝ τ μ.c :=
    AnalyticAt.comp (x := μ.c) (f := data μ t) (g := duration μ.tail σ)
      (endpoint_regular (p := (knobs μ,t)) hp.hits.1 h hs).1 (analytic_data μ t)
  have hn : DifferentiableAt ℝ N (τ μ.c,μ.c) := by
    rw [he]
    have hdata : ContDiffAt ℝ ω (fun p : ℝ × ℝ => data μ t p.2) (j,μ.c) :=
      (analytic_data μ t).contDiffAt.comp (j,μ.c) contDiffAt_snd
    have hz : ContDiffAt ℝ ω (fun p : ℝ × ℝ => peak μ.tail (data μ t p.2)) (j,μ.c) :=
      ContDiffAt.comp (g := peak μ.tail) (f := fun p : ℝ × ℝ => data μ t p.2) (j,μ.c)
        (peak_smooth (p := (knobs μ,t)) μ.tail hp.hits.1) hdata
    have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1,peak μ.tail (data μ t p.2)))
        (j,μ.c) := (contDiffAt_fst.prodMk hz).analyticAt.differentiableAt
    exact ((state_analytic (hp.path hj)).differentiableAt.comp (j,μ.c) hc).snd.snd
  have hx : Xp μ j t = 0 := (physical_iff.mp h).1.hit
  have hd : HasDerivAt (fun r => N (r,μ.c)) 0 (τ μ.c) := by
    rw [he]
    have d := (hp.ode hj).dy
    rw [hx,neg_zero] at d
    exact d
  have ho := Septic.Endpoint.moving_derivative hn.hasFDerivAt ht.differentiableAt.hasDerivAt hd
  rw [zero_mul,add_zero,he] at ho
  exact ho

theorem end_gap (hp : live μ t) :
    HasDerivAt (gap μ t) (W μ t (L μ t) - W μ t (R μ t)) μ.c := by
  have e := hp.excursion
  have hle := (e.left.trans e.right).le
  have du := end_ordinate hp (left_mem_Icc.mpr hle) e.contacts.1
    (show 0 < (-1:ℝ) * L μ t by simpa using e.left)
  have dv := end_ordinate hp (right_mem_Icc.mpr hle) e.contacts.2
    (show 0 < (1:ℝ) * R μ t by simpa using e.right)
  refine (((du.pow 2).sub (dv.pow 2)).div_const (2:ℝ)).congr_deriv ?_
  change ((2:ℝ) * (Yp μ (L μ t) t) ^ (2-1) * deriv (y μ t (L μ t)) μ.c -
    2 * (Yp μ (R μ t) t) ^ (2-1) * deriv (y μ t (R μ t)) μ.c) / 2 = _
  simp only [W,e.start,e.finish,force_zero,sub_zero,zero_mul,add_zero]
  ring

end Rotor.OddRotate
end
