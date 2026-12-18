import DivideAnalytic
import DoubleChart

/-! A one-variable analytic Morse coordinate at a strict quadratic maximum.
The inverse chart will give the two signs of the same square-root expansion. -/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.MBranch

variable {f : ℝ → ℝ} {t : ℝ}

theorem first (ha : AnalyticAt ℝ f t) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g t ∧
      (∀ᶠ x in 𝓝 t, f x = f t + (x-t)*g x) ∧
      deriv f t = g t ∧ deriv (deriv f) t = 2 * deriv g t := by
  let F := fun p : ℝ × ℝ => f (t+p.1)
  have hF : AnalyticAt ℝ F (0,0) := by
    apply AnalyticAt.comp (f := fun p : ℝ × ℝ => t+p.1)
    · simpa using ha
    · exact analyticAt_const.add analyticAt_fst
  obtain ⟨G,hG,hE⟩ := Divide.factor hF
  let L := fun x : ℝ => (x-t,(0:ℝ))
  have hL : AnalyticAt ℝ L t := (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  have hLt : L t = (0,0) := by simp [L]
  let g := G ∘ L
  have hg : AnalyticAt ℝ g t := AnalyticAt.comp (f := L) (by rw [hLt]; exact hG) hL
  have ht : Tendsto L (𝓝 t) (𝓝 (0,0)) := hLt ▸ hL.continuousAt.tendsto
  have e : ∀ᶠ x in 𝓝 t, f x = f t + (x-t)*g x := by
    filter_upwards [ht.eventually hE] with x hx
    change f (t+(x-t)) - f (t+0) = (x-t)*g x at hx
    rw [add_sub_cancel, add_zero] at hx
    linarith
  have E : deriv f =ᶠ[𝓝 t] fun x => g x + (x-t)*deriv g x := by
    filter_upwards [hg.eventually_analyticAt,e.eventually_nhds] with x hx h
    have D := (hasDerivAt_const x (f t)).add
      (((hasDerivAt_id' x).sub_const t).mul hx.differentiableAt.hasDerivAt)
    simpa using (D.congr_of_eventuallyEq (f₁ := f) h).deriv
  refine ⟨g,hg,e,by simpa using E.eq_of_nhds,?_⟩
  have D := hg.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' t).sub_const t).mul hg.deriv.differentiableAt.hasDerivAt)
  rw [E.deriv_eq]
  refine D.deriv.trans ?_
  ring

theorem second (ha : AnalyticAt ℝ f t) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r t ∧ deriv (deriv f) t = 2*r t ∧
      ∀ᶠ x in 𝓝 t, f x = f t + deriv f t*(x-t) + (x-t)^2*r x := by
  obtain ⟨g,hg,he,hf,hf'⟩ := first ha
  obtain ⟨r,hr,hj,hd,_⟩ := first hg
  refine ⟨r,hr,by rw [hf',hd],?_⟩
  filter_upwards [he,hj] with x hx hy
  rw [hx,hy,hf]
  ring

theorem morse (ha : AnalyticAt ℝ f t) (hd : deriv f t = 0)
    (hn : deriv (deriv f) t < 0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ t ∧ ψ t = 0 ∧
      deriv ψ t = √(-deriv (deriv f) t/2) ∧
      ∀ᶠ x in 𝓝 t, f x = f t - (ψ x)^2 := by
  obtain ⟨r,hr,he,hj⟩ := second ha
  have hp : 0 < -r t := by linarith
  let w := fun x => √(-r x)
  have hw : AnalyticAt ℝ w t := (hr.neg.contDiffAt.sqrt hp.ne').analyticAt
  let ψ := fun x => (x-t)*w x
  have hψ : AnalyticAt ℝ ψ t := (analyticAt_id.sub analyticAt_const).mul hw
  refine ⟨ψ,hψ,by simp [ψ],?_,?_⟩
  · have d := ((hasDerivAt_id' t).sub_const t).mul hw.differentiableAt.hasDerivAt
    refine d.deriv.trans ?_
    simp only [one_mul,sub_self,zero_mul,add_zero,w,show -deriv (deriv f) t/2 = -r t by linarith]
  filter_upwards [hj,hr.neg.continuousAt.eventually (eventually_gt_nhds hp)] with x hx hg
  simp only [ψ,w,mul_pow,Real.sq_sqrt (show 0 ≤ -r x from hg.le)]
  rw [hx,hd]
  ring

theorem inverse {ψ : ℝ → ℝ} (ha : AnalyticAt ℝ ψ t) (hz : ψ t = 0)
    (hp : 0 < deriv ψ t) :
    ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧ T 0 = t ∧ deriv T 0 = 1/deriv ψ t ∧
      ∀ᶠ u in 𝓝 0, ψ (T u) = u := by
  let F := fun p : ℝ × ℝ => ψ p.2 - p.1
  have hF : ContDiffAt ℝ ω F (0,t) :=
    (ha.contDiffAt.comp (f := Prod.snd) _ contDiffAt_snd).sub contDiffAt_fst
  have he : F (0,t) = 0 := by simp [F,hz]
  have hd : deriv (fun s => F (0,s)) t ≠ 0 := by simpa [F] using hp.ne'
  obtain ⟨T,hT,ht,eq⟩ := DoubleChart.solve hF he hd
  have hm : Tendsto (fun u => (u,T u)) (𝓝 0) (𝓝 (0,t)) := by
    simpa only [hT,id_eq] using
      (show ContinuousAt (fun u => (u,T u)) 0 from
        continuousAt_id.prodMk ht.continuousAt).tendsto
  have H : ∀ᶠ u in 𝓝 0, ψ (T u) = u := by
    filter_upwards [hm.eventually eq] with u hu
    exact sub_eq_zero.mp (hu.mpr rfl)
  refine ⟨T,ht.analyticAt,hT,?_,H⟩
  have h : DifferentiableAt ℝ ψ (T 0) := by rw [hT]; exact ha.differentiableAt
  have d := h.hasDerivAt.comp 0 ht.analyticAt.differentiableAt.hasDerivAt
  have De := d.unique ((hasDerivAt_id' 0).congr_of_eventuallyEq (f₁ := ψ ∘ T) H)
  rw [hT] at De
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans De)

end Rotor.MBranch
end
