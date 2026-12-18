import DivideSlot

/-! A local analytic divided difference with arbitrary Banach parameters. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Divide

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : Space P → ℝ} {x : P}

theorem factor (h : AnalyticAt ℝ f (0,x)) :
    ∃ g : Space P → ℝ, AnalyticAt ℝ g (0,x) ∧
      ∀ᶠ y in 𝓝 ((0,x) : Space P), f y - f (0,y.2) = y.1 * g y := by
  obtain ⟨p,hp⟩ := h
  let q := quotient p
  let b : Space P := (0,x)
  let g := fun y => q.sum (y-b)
  have hq : HasFPowerSeriesAt q.sum q 0 :=
    ⟨_,q.hasFPowerSeriesOnBall (positive p hp.radius_pos)⟩
  have ha : AnalyticAt ℝ (fun y => y-b) b := analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun y => y-b) (𝓝 b) (𝓝 0) := by
    simpa using ha.continuousAt.tendsto
  have hc : ContinuousAt (fun y : Space P => ((0,y.2) : Space P)) b :=
    continuousAt_const.prodMk continuousAt_snd
  have hg : AnalyticAt ℝ q.sum (b-b) := by rw [sub_self]; exact hq.analyticAt
  refine ⟨g,hg.comp (f := fun y => y-b) ha,?_⟩
  filter_upwards [hp.eventually_hasSum_sub,hc.eventually hp.eventually_hasSum_sub,
    ht.eventually hq.eventually_hasSum_sub] with y hy hz hr
  have hs := (hasSum_nat_add_iff' 1).mpr (hy.sub hz)
  have he : (fun _ : Fin 0 => y - b) = (fun _ : Fin 0 => ((0,y.2) : Space P) - b) :=
    funext fun i => Fin.elim0 i
  simp only [Finset.sum_range_one,show ((0,x) : Space P) = b from rfl,he,sub_self,
    sub_zero] at hs
  simp only [sub_zero] at hr
  apply hs.unique
  refine (hr.mul_left y.1).congr_fun ?_
  intro n
  have hj : ((0,y.2) : Space P) - b = (0,(y-b).2) := by ext <;> simp [b]
  rw [hj]
  simpa only [b,Prod.fst_sub,sub_zero] using telescope p (y-b) n

def divide (f : Space P → ℝ) (p : Space P) : ℝ :=
  if p.1 = 0 then deriv (fun η => f (η,p.2)) 0 else f p / p.1

theorem analytic (h : AnalyticAt ℝ f (0,x)) (hz : ∀ᶠ y in 𝓝 x, f (0,y) = 0) :
    AnalyticAt ℝ (divide f) (0,x) := by
  obtain ⟨g,hg,he⟩ := factor h
  have hs : ∀ᶠ y in 𝓝 ((0,x) : Space P), f y = y.1 * g y := by
    filter_upwards [he,continuousAt_snd.eventually hz] with y hy hy'
    rwa [hy',sub_zero] at hy
  apply hg.congr
  filter_upwards [hs.eventually_nhds,hg.eventually_analyticAt] with y hy hy'
  obtain ⟨η,v⟩ := y
  by_cases hη : η = 0
  · subst η
    have hc : ContDiffAt ℝ ω (fun t : ℝ => (t,v)) 0 := contDiffAt_id.prodMk contDiffAt_const
    have hd := (hasDerivAt_id' (0:ℝ)).mul
      (hy'.comp (f := fun t : ℝ => (t,v)) hc.analyticAt).differentiableAt.hasDerivAt
    have hder : HasDerivAt (fun u => f (u,v)) (g (0,v)) 0 := by
      have heq : (fun u => f (u,v)) =ᶠ[𝓝 0] fun u => u * g (u,v) :=
        hc.continuousAt.eventually hy
      apply HasDerivAt.congr_of_eventuallyEq _ heq
      simpa using! hd
    simpa [divide] using hder.deriv.symm
  · simp only [divide,ite_eq_right hη,hy.self_of_nhds]
    field_simp

end Rotor.Divide
end
