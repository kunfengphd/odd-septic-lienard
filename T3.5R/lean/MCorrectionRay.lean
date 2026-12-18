import MBranchSeries
import WLeadEven

/-! A moving ray through a fixed-peak slice of an analytic displacement.
Its first quotient at the reference parameter only involves the parameter
direction, because the peak derivative vanishes there. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Correction
open DoubleChart

variable {F : Args → ℝ} {b z : ℝ}

theorem even2 {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), f t = f 0 + t^2*g t) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), g (-t) = g t := by
  obtain ⟨g,hg,_,hw⟩ := MBranch.second ha
  have hw' : ∀ᶠ t in 𝓝 (0:ℝ), f t = f 0 + t^2*g t := by
    simpa only [WLead.even_slope ha he,sub_zero,zero_mul,add_zero] using hw
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  refine ⟨g,hg,hw',?_⟩
  filter_upwards [hn.eventually hw',hw',he] with t hn' hp h
  by_cases ht : t = 0
  · simp [ht]
  rw [hn',hp,neg_sq] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) (add_left_cancel h)

theorem directional (ha : ContDiffAt ℝ ω F ((0,b),z))
    (hs : deriv (fun v => F ((0,b),v)) z = 0) (u v : ℝ) :
    deriv (fun q => F ((0,b+q*u),z+q*v)) 0 = deriv (fun s => F ((0,s),z)) b * u := by
  let D := fderiv ℝ F ((0,b),z)
  have df := ha.analyticAt.differentiableAt.hasFDerivAt
  have db : HasDerivAt (fun s => F ((0,s),z)) (D ((0,1),0)) b :=
    df.comp_hasDerivAt_of_eq b (((hasDerivAt_const b (0:ℝ)).prodMk
      (hasDerivAt_id' b)).prodMk (hasDerivAt_const b z)) rfl
  have dz : HasDerivAt (fun s => F ((0,b),s)) (D ((0,0),1)) z :=
    df.comp_hasDerivAt_of_eq z ((hasDerivAt_const z ((0,b) : ℝ × ℝ)).prodMk
      (hasDerivAt_id' z)) rfl
  have dq : HasDerivAt (fun q => F ((0,b+q*u),z+q*v)) (D ((0,u),v)) 0 := by
    have d (a x : ℝ) : HasDerivAt (fun q => a+q*x) x 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add a
    exact df.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (d b u)).prodMk (d z v)) (by simp)
  have split : (((0,u),v) : Args) =
      u • (((0,1),0) : Args) + v • (((0,0),1) : Args) := by ext <;> simp
  rw [dz.deriv] at hs
  rw [db.deriv,dq.deriv,split,map_add,map_smul,map_smul,hs,smul_zero,add_zero,
    smul_eq_mul,mul_comm]

theorem ray (ha : ContDiffAt ℝ ω F ((0,b),z))
    (hs : deriv (fun v => F ((0,b),v)) z = 0)
    {u v : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      g 0 = deriv (fun s => F ((0,s),z)) b * u 0 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), F ((η,b+η^2*u η),z+η^2*v η) - F ((η,b),z) = η^2*g η := by
  let A := fun p : ℝ × ℝ => ((p.2,b+p.1*u p.2),z+p.1*v p.2)
  have hA : ContDiffAt ℝ ω A (0,0) := by
    have h₁ : ContDiffAt ℝ ω u 0 := hu.contDiffAt
    have h₂ : ContDiffAt ℝ ω v 0 := hv.contDiffAt
    unfold A
    fun_prop
  have h : AnalyticAt ℝ (F ∘ A) (0,0) :=
    AnalyticAt.comp (f := A) (by simp only [A,zero_mul,add_zero]; exact ha.analyticAt)
      hA.analyticAt
  obtain ⟨G,hG,hE⟩ := Divide.factor h
  let L := fun η : ℝ => (η^2,η)
  have hl : ContDiffAt ℝ ω L 0 := by unfold L; fun_prop
  have ht : Tendsto L (𝓝 0) (𝓝 (0,0)) := by simpa [L] using hl.continuousAt.tendsto
  refine ⟨G ∘ L,AnalyticAt.comp (f := L) (by simpa [L] using hG) hl.analyticAt,?_,?_⟩
  · have hc : ContDiffAt ℝ ω (fun q : ℝ => (q,(0:ℝ))) 0 := by fun_prop
    have e : (fun q => F ((0,b+q*u 0),z+q*v 0)) =ᶠ[𝓝 0]
        fun q => F ((0,b),z) + q*G (q,0) := by
      filter_upwards [hc.continuousAt.eventually hE] with q hq
      simp only [Function.comp_apply,A,zero_mul,add_zero] at hq
      exact (sub_eq_iff_eq_add'.mp hq)
    have d := (hasDerivAt_const (0:ℝ) (F ((0,b),z))).add ((hasDerivAt_id' (0:ℝ)).mul
      (hG.comp (f := fun q : ℝ => (q,0)) hc.analyticAt).differentiableAt.hasDerivAt)
    rw [← directional ha hs (u 0) (v 0),e.deriv_eq]
    simpa only [Function.comp_apply,L,zero_pow (by decide : 2 ≠ 0),one_mul,zero_mul,
      zero_add,add_zero] using! d.deriv.symm
  filter_upwards [ht.eventually hE] with η hη
  simpa only [Function.comp_apply,A,L,zero_mul,add_zero] using hη

end Rotor.Correction
end
