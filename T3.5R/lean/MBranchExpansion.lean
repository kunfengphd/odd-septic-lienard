import MBranchChart

/-! Sharp square-root asymptotics of the peak heights at a positive fold.
The expansion holds for the actual inner and outer cycles at every parameter
in a sufficiently small left neighborhood of the fold. -/
open Filter Real Set Asymptotics
open scoped Topology
noncomputable section
namespace Rotor.MBranch
open OddOrbit OddRotate DGlobal

variable {μ : Model} {t C : ℝ} {T u : ℝ → ℝ}

theorem estimate (ha : AnalyticAt ℝ T 0)
    (hu : Tendsto u (𝓝[<] C) (𝓝 0)) (hs : ∀ᶠ c in 𝓝[<] C, (u c)^2 = C-c) :
    (fun c => T (u c) - (T 0 + deriv T 0 * u c)) =O[𝓝[<] C] (fun c => C-c) := by
  obtain ⟨r,hr,_,he⟩ := second ha
  apply isBigO_iff.mpr
  refine ⟨|r 0|+1,?_⟩
  have h := hr.continuousAt.abs.eventually (eventually_lt_nhds
    (show |r 0| < |r 0|+1 by linarith))
  filter_upwards [hu.eventually he,hu.eventually h,hs] with c hc ht hx
  rw [hc,sub_zero,add_sub_cancel_left,hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

theorem square_root (h : coeff μ) (hc : 0 < μ.c) (hp : critical μ t) :
    0 < coefficient μ t ∧
    ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧ T 0 = t ∧ deriv T 0 = coefficient μ t ∧
      (∀ᶠ c in 𝓝[<] μ.c, 0 < c ∧ T (-√(μ.c-c)) < t ∧ t < T (√(μ.c-c)) ∧
        FullPair (vary μ c) (T (-√(μ.c-c))) (T (√(μ.c-c)))) ∧
      ((fun c => T (-√(μ.c-c)) - (t - coefficient μ t * √(μ.c-c)))
        =O[𝓝[<] μ.c] (fun c => μ.c-c)) ∧
      ((fun c => T (√(μ.c-c)) - (t + coefficient μ t * √(μ.c-c)))
        =O[𝓝[<] μ.c] (fun c => μ.c-c)) := by
  obtain ⟨T,ha,h0,h1,hd,he⟩ := chart h hc hp
  have hq : Tendsto (fun c => √(μ.c-c)) (𝓝[<] μ.c) (𝓝 0) := by
    have H : ContinuousAt (fun c => √(μ.c-c)) μ.c := by fun_prop
    simpa only [sub_self,Real.sqrt_zero] using H.continuousWithinAt (s := Iio μ.c) |>.tendsto
  have hn : Tendsto (fun c => -√(μ.c-c)) (𝓝[<] μ.c) (𝓝 0) := by
    simpa only [neg_zero] using hq.neg
  have hs : ∀ᶠ c in 𝓝[<] μ.c, (√(μ.c-c))^2 = μ.c-c := by
    filter_upwards [self_mem_nhdsWithin] with c (hc' : c < μ.c)
    exact Real.sq_sqrt (sub_nonneg.mpr hc'.le)
  refine ⟨hd.trans_eq h1,T,ha,h0,h1,?_,?_,?_⟩
  · have H : Fold (vary μ) μ.c := ⟨hc,t,hp⟩
    filter_upwards [hn.eventually he,hq.eventually he,hs,
      nhdsWithin_le_nhds (Ioi_mem_nhds hc),self_mem_nhdsWithin] with
      c hl hr hx (hc' : 0 < c) (hc'' : c < μ.c)
    have hv := Real.sqrt_pos.mpr (sub_pos.mpr hc'')
    have hl' := hl.2.2.1 (neg_neg_of_pos hv)
    have hr' := hr.2.2.2 hv
    rw [neg_sq,hx,sub_sub_cancel] at hl
    rw [hx,sub_sub_cancel] at hr
    exact ⟨hc',hl',hr',fullPair (μ := vary μ c) h.adm hc'.le (h.cSweep.under H hc' hc'').2
      (hl'.trans hr') hl.1 hr.1 hl.2.1 hr.2.1⟩
  · have hsn : ∀ᶠ c in 𝓝[<] μ.c, (-√(μ.c-c))^2 = μ.c-c := by
      simpa only [neg_sq] using hs
    simpa only [h0,h1,mul_neg,← sub_eq_add_neg] using estimate ha hn hsn
  simpa only [h0,h1] using estimate ha hq hs

end Rotor.MBranch
end
