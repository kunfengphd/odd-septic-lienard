import VarEnergy

/-! Reflection of the signed flow. Unlike an argument based on a
return map at a fixed section, this identity is exact off the zero set. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.WLead
open VarFlow

variable {l : Tail} {w η a b c h s y : ℝ}

theorem reversed_hit
    (hf : PhysicalHit l (peak l ((w,η,a,b,c),h)) s y) :
    PhysicalHit l (peak l ((w,-η,a,b,c),h)) (-s) (-y) := by
  obtain ⟨f,h₀,hd,hx,hy,hn,hp⟩ := hf
  refine ⟨fun t => ((f (-t)).1,-(f (-t)).2),?_,?_,?_,?_,neg_ne_zero.mpr hn,?_⟩
  · simp only [neg_zero,h₀,peak,friction,neg_mul]
  · intro t ht
    have hm : -t ∈ uIcc 0 s := by
      rcases le_total 0 s with hs|hs
      · rw [uIcc_of_le hs]
        rw [uIcc_of_ge (neg_nonpos.mpr hs)] at ht
        constructor <;> linarith [ht.1,ht.2]
      · rw [uIcc_of_ge hs]
        rw [uIcc_of_le (neg_nonneg.mpr hs)] at ht
        constructor <;> linarith [ht.1,ht.2]
    have ds := (hasDerivAt_id' t).neg
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hd _ hm)
    have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hd _ hm)
    have H := (dx.scomp t ds).prodMk (dy.scomp t ds).neg
    convert! H using 1
    simp [peak,friction,sub_eq_add_neg,add_comm]
  · simpa only [neg_neg] using hx
  · simpa only [neg_neg] using congrArg Neg.neg hy
  · intro u hu
    simpa only [mul_neg,neg_neg] using hp u hu

theorem energy_odd (hp : ((w,η,a,b,c),h) ∈ domain l) :
    ((w,-η,a,b,c),h) ∈ domain l ∧
    energy l ((w,-η,a,b,c),h) = -energy l ((w,η,a,b,c),h) := by
  obtain ⟨_,ht,s,r,u,v,hs,hr,hu,hv,_⟩ := hp
  have h₁ := reversed_hit hv
  have h₂ := reversed_hit hu
  have hm := neg_lt_zero.mpr hr
  have hp' := neg_pos.mpr hs
  refine ⟨⟨_,ht,-r,-s,-v,-u,hm,hp',h₁,h₂,rfl⟩,?_⟩
  rw [energy_eq h₁ h₂ hm hp',energy_eq hu hv hs hr]
  ring

theorem quotient_even {g : ℝ → ℝ} (hd : ∀ᶠ t in 𝓝 (0:ℝ), ((w,t,a,b,c),h) ∈ domain l)
    (H : ∀ᶠ t in 𝓝 (0:ℝ), energy l ((w,t,a,b,c),h) = t * g t) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (-t) = g t := by
  have he : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0:ℝ))
  filter_upwards [hd,H,he.eventually H] with t ht h₁ h₂
  by_cases h : t = 0
  · simp [h]
  have eq := (energy_odd ht).2
  rw [h₁,h₂,neg_mul,neg_inj] at eq
  exact mul_left_cancel₀ h eq
end Rotor.WLead
end
