import OddFold

/-! At a stationary root, the graph of the unfolding parameter and the
constant-parameter line have the same tangent. The second derivatives of
the restricted surface therefore differ only in the acceleration term. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddRotate
open OddOrbit

variable {μ : Model} {t : ℝ} {C : ℝ → ℝ}

theorem implicit_second {F : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 2 F (C t,t))
    (ha : AnalyticAt ℝ C t) (hz : ∀ᶠ s in 𝓝 t, F (C s,s) = 0)
    (hp : 0 < deriv (fun c => F (c,t)) (C t))
    (hd : deriv (fun s => F (C t,s)) t = 0) :
    deriv C t = 0 ∧ deriv (deriv (fun s => F (C t,s))) t =
      -deriv (fun c => F (c,t)) (C t) * deriv (deriv C) t := by
  let D := fderiv ℝ F
  let H := fderiv ℝ D (C t,t)
  have dF := (hu.differentiableAt two_ne_zero).hasFDerivAt
  have dD : DifferentiableAt ℝ D (C t,t) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have h₁ : HasDerivAt (fun c => F (c,t)) (D (C t,t) (1,0)) (C t) :=
    dF.comp_hasDerivAt_of_eq (C t) ((hasDerivAt_id' (C t)).prodMk (hasDerivAt_const (C t) t)) rfl
  have h₂ : HasDerivAt (fun s => F (C t,s)) (D (C t,t) (0,1)) t :=
    dF.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (C t)).prodMk (hasDerivAt_id' t)) rfl
  rw [h₁.deriv] at hp ⊢
  rw [h₂.deriv] at hd
  have hm : ContinuousAt (fun s => (C s,s)) t := ha.continuousAt.prodMk continuousAt_id
  have hf : ContinuousAt (fun s => (C t,s)) t := continuousAt_const.prodMk continuousAt_id
  have hj : ∀ᶠ s in 𝓝 t, D (C s,s) (deriv C s,1) = 0 := by
    filter_upwards [hm.eventually (hu.eventually (by simp)),ha.eventually_analyticAt,
      hz.eventually_nhds] with s hs hs' hh
    have d : HasDerivAt (fun r => F (C r,r)) (D (C s,s) (deriv C s,1)) s :=
      (hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq s
        (hs'.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id' s)) rfl
    exact d.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hh)
  have hC : deriv C t = 0 := by
    have he := hj.self_of_nhds
    have split : ((deriv C t,1) : ℝ × ℝ) = deriv C t • ((1,0) : ℝ × ℝ) + (0,1) := by
      ext <;> simp
    rw [split,map_add,map_smul,smul_eq_mul,hd,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hp.ne'
  refine ⟨hC,?_⟩
  have df : HasDerivAt (fun s => D (C t,s)) (H (0,1)) t :=
    dD.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t (C t)).prodMk (hasDerivAt_id' t)) rfl
  have dm : HasDerivAt (fun s => D (C s,s)) (H (0,1)) t :=
    dD.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((ha.differentiableAt.hasDerivAt.congr_deriv hC).prodMk (hasDerivAt_id' t)) rfl
  have frozen : deriv (fun s => F (C t,s)) =ᶠ[𝓝 t] fun s => D (C t,s) (0,1) := by
    filter_upwards [hf.eventually (hu.eventually (by simp))] with s hs
    have ds : HasDerivAt (fun r => F (C t,r)) (D (C t,s) (0,1)) s :=
      (hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq s
        ((hasDerivAt_const s (C t)).prodMk (hasDerivAt_id' s)) rfl
    exact ds.deriv
  have dfr : HasDerivAt (fun s => D (C t,s) (0,1)) (H (0,1) (0,1)) t := by
    simpa only [map_zero,add_zero] using df.clm_apply (hasDerivAt_const t ((0,1) : ℝ × ℝ))
  have dv := ha.deriv.differentiableAt.hasDerivAt.prodMk (hasDerivAt_const t (1:ℝ))
  have he := (dm.clm_apply dv).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hj)
  have fac : ((deriv (deriv C) t,0) : ℝ × ℝ) =
      deriv (deriv C) t • ((1,0) : ℝ × ℝ) := by ext <;> simp
  rw [hC,fac,map_smul,smul_eq_mul] at he
  rw [frozen.deriv_eq,dfr.deriv]
  linarith only [he]

theorem graph_second (hp : live μ t) (ha : AnalyticAt ℝ C t) (he : C t = μ.c)
    (hz : ∀ᶠ s in 𝓝 t, E (vary μ (C s)) s = 0) (hd : deriv (E μ) t = 0) :
    deriv C t = 0 ∧ deriv (deriv (E μ)) t =
      -deriv (gap μ t) μ.c * deriv (deriv C) t := by
  have hF : ContDiffAt ℝ 2 (Function.uncurry (surface μ)) (C t,t) := by
    rw [he]
    exact (joint hp).of_le (by simp)
  have h₁ : 0 < deriv (fun c => surface μ c t) (C t) := by rw [he]; exact transverse hp
  have h₂ : deriv (surface μ (C t)) t = 0 := by rw [he]; exact hd
  have h := implicit_second (C := C) hF ha hz h₁ h₂
  rw [he] at h
  exact h

theorem quadratic_fold (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (ha : AnalyticAt ℝ C t) (he : C t = μ.c)
    (hz : ∀ᶠ s in 𝓝 t, E (vary μ (C s)) s = 0) (hd : deriv (E μ) t = 0) :
    deriv C t = 0 ∧ deriv (deriv C) t ≠ 0 ∧
    deriv (deriv (E μ)) t = -deriv (gap μ t) μ.c * deriv (deriv C) t := by
  obtain ⟨h₁,h₂⟩ := graph_second hp ha he hz hd
  have h₀ := hz.self_of_nhds
  rw [he] at h₀
  have hn := (nondegenerate h hc hp h₀ hd).2.1
  refine ⟨h₁,?_,h₂⟩
  intro he'
  exact hn (by rw [h₂,he',mul_zero])

theorem exists_quadratic_fold (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : live μ t)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C t ∧ C t = μ.c ∧ deriv C t = 0 ∧
      deriv (deriv C) t ≠ 0 ∧
      deriv (deriv (E μ)) t = -deriv (gap μ t) μ.c * deriv (deriv C) t ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (μ.c,t), live (vary μ p.1) p.2 ∧
        (E (vary μ p.1) p.2 = 0 ↔ C p.2 = p.1) := by
  obtain ⟨C,ha,he,_,hj⟩ := local_graph hp hz
  have hm : ContinuousAt (fun s => (C s,s)) t := ha.continuousAt.prodMk continuousAt_id
  have hz' : ∀ᶠ s in 𝓝 t, E (vary μ (C s)) s = 0 := by
    rw [← he] at hj
    exact (hm.eventually hj).mono fun _ hs => hs.2.mpr rfl
  obtain ⟨h₁,h₂,h₃⟩ := quadratic_fold h hc hp ha he hz' hd
  exact ⟨C,ha,he,h₁,h₂,h₃,hj⟩

end Rotor.OddRotate
end
