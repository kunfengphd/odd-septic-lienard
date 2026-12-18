import CaptureEnergy

/-! One comparison inequality on a closed excursion. This proof uses
a bounded exponential multiplier only on a possible violation interval.
No quotient is evaluated at a joint stop. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {s t l r U a b c : ℝ} {x p u g P : ℝ → ℝ}

theorem no_violation {Z : ℝ → ℝ} (hst : s ≤ t)
    (ac : AbsolutelyContinuousOnInterval Z s t)
    (start : Z s ≤ 0)
    (hd : ∀ᵐ j, j ∈ Icc s t → 0 ≤ Z j → ∃ d, HasDerivAt Z d j ∧ d ≤ 5.2 * Z j) :
    Z t ≤ 0 := by
  by_contra! bad
  obtain ⟨l,r,hl,hlr,hr,el,er,band⟩ := passage hst
    (by rw [← uIcc_of_le hst]; exact ac.continuousOn) start le_rfl bad
  have a : AbsolutelyContinuousOnInterval Z l r :=
    ac.mono (by rw [uIcc_of_le hlr,uIcc_of_le hst]; exact Icc_subset_Icc hl hr)
  let F := fun j : ℝ => Real.exp (-(5.2*j))
  have hF : AbsolutelyContinuousOnInterval F l r :=
    (show ContDiff ℝ 1 F by unfold F; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hm : 0 ≤ (-(F*Z)) r - (-(F*Z)) l := by
    rw [← (hF.mul a).neg.integral_deriv_eq_sub]
    apply intervalIntegral.integral_nonneg_of_ae_restrict hlr
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with z hz hzr
    obtain ⟨d,hz',hd'⟩ := hz (Icc_subset_Icc hl hr hzr) (band z hzr).1
    have hF' : HasDerivAt F (F z * (-5.2)) z := by
      simpa only [F,mul_one,Pi.neg_apply] using (((hasDerivAt_id' z).const_mul (5.2:ℝ)).neg).exp
    change 0 ≤ deriv (-(F*Z)) z
    rw [((hF'.mul hz').neg).deriv]
    linarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ F z from (Real.exp_pos _).le)]
  simp only [Pi.neg_apply,Pi.mul_apply,el,er,mul_zero,neg_zero,sub_zero] at hm
  exact (mul_pos (show 0 < F r from Real.exp_pos _) bad).not_ge (neg_nonneg.mp hm)

theorem signed_bound {p P σ f g u U : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hf : -2.6 ≤ f) (hg : σ*(g-f) ≤ 0) (hu : σ*(u-U) ≤ 0)
    (h : 0 ≤ σ*(p^2-P^2)) :
    σ * (2*p*((-f*p+u)-(-g*P+U))) ≤ 5.2*(σ*(p^2-P^2)) := by
  have hs : 0 ≤ σ*(p-P) := by
    by_cases e : 0 < p+P
    · exact nonneg_of_mul_nonneg_left (show 0 ≤ σ*(p-P)*(p+P) by linarith only [h]) e
    · rw [show p = P by linarith,sub_self,mul_zero]
  have h₁ := mul_nonneg (by linarith : 0 ≤ f + 2.6) (mul_nonneg hp hs)
  have h₂ := mul_nonneg hP hs
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hP) hg
  have h₄ := mul_nonpos_of_nonneg_of_nonpos hp hu
  linarith only [h₁,h₂,h₃,h₄]

structure Profile (g P : ℝ → ℝ) (U l r : ℝ) : Prop where
  nonneg : ∀ q ∈ Icc l r, 0 ≤ P q
  reg : ContDiffOn ℝ 1 (fun z => (P z)^2) (Icc l r)
  law : ∀ q ∈ Icc l r, HasDerivWithinAt (fun z => (P z)^2) (2*(-q-g q*P q+U)) (Icc l r) q

theorem Profile.compare {σ : ℝ} (H : Profile g P U l r)
    (box : Box a b c) (hst : s ≤ t)
    (hx : AbsolutelyContinuousOnInterval x s t) (hp : AbsolutelyContinuousOnInterval p s t)
    (cover : MapsTo x (Icc s t) (Icc l r)) (orient : ∀ z ∈ Icc s t, 0 ≤ p z)
    (dyn : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (p z) z ∧
      HasDerivAt p (-x z-damp a b c (x z)*p z+u z) z ∧
      σ*(g (x z)-damp a b c (x z)) ≤ 0 ∧ σ*(u z-U) ≤ 0)
    (start : σ*((p s)^2-(P (x s))^2) ≤ 0) :
    σ*((p t)^2-(P (x t))^2) ≤ 0 := by
  obtain ⟨_,hl⟩ := H.reg.exists_lipschitzOnWith one_ne_zero (convex_Icc l r) isCompact_Icc
  have hX : MapsTo x [[s,t]] (Icc l r) := by rw [uIcc_of_le hst]; exact cover
  have ac : AbsolutelyContinuousOnInterval (fun j => σ*((p j)^2-(P (x j))^2)) s t := by
    apply (((hp.mul hp).sub (hl.comp_absolutelyContinuousOnInterval hX hx)).const_mul σ).congr
    intro z _
    simp only [sq,Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
  apply no_violation hst ac start
  filter_upwards [dyn,volume.ae_ne s,volume.ae_ne t] with z hz zs zt hs h
  obtain ⟨hd,hd',hg,hu⟩ := hz hs
  have dh := (H.law _ (cover hs)).comp_hasDerivAt z hd
    (Filter.Eventually.mono (Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm zs))
      (lt_of_le_of_ne hs.2 zt)) fun _ hj => cover hj)
  have hD := (((hd'.pow 2).sub dh).const_mul σ)
  refine ⟨_,hD,?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linarith only [signed_bound (orient _ hs) (H.nonneg _ (cover hs))
    (damp_lower box _) hg hu h]

end Rotor.Trap
end
