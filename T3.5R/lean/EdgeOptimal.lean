import EdgeHolder

/-! Optimality of the two-point Hölder exponent already follows by
comparison with the endpoint alone. For k=1 the derivative is Lipschitz,
but its two one-sided derivatives at the join are distinct. -/
open Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace Rotor.Edge

variable {k : ℕ} {γ d : ℝ} {f B : ℝ → ℝ}

theorem Data.slope_negative (h : Data k d f B) : slope k f 0 < 0 := by
  have hk := h.order
  have hf := h.positive
  unfold slope
  rw [zero_mul,add_zero]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem Data.no_point_bound (h : Data k d f B) (hγ : (k:ℝ)⁻¹ < γ) (C : ℝ) :
    ¬ ∀ᶠ a in 𝓝 (0:ℝ), |deriv B a - deriv B 0| ≤ C*|a|^γ := by
  intro hf
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.order
  have hd := h.scale
  have ht : 0 < (k:ℝ)*γ - 1 := by
    have he := mul_lt_mul_of_pos_left hγ hk
    rw [mul_inv_cancel₀ hk.ne'] at he
    exact sub_pos.mpr he
  have h₁ : Tendsto (fun ρ => |slope k f ρ|) (𝓝[>] (0:ℝ)) (𝓝 |slope k f 0|) :=
    h.slope_analytic.continuousAt.abs.continuousWithinAt
  have hr : Continuous (fun ρ : ℝ => C*d^γ*ρ^((k:ℝ)*γ-1)) := by
    have ht' := ht.le
    fun_prop
  have h₂ : Tendsto (fun ρ : ℝ => C*d^γ*ρ^((k:ℝ)*γ-1)) (𝓝[>] 0) (𝓝 0) := by
    have hv := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [Real.zero_rpow ht.ne',mul_zero] using hv
  have he : |slope k f 0| ≤ 0 := by
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [nhdsWithin_le_nhds ((axis_limit h.order d).eventually hf),
      h.response_left,self_mem_nhdsWithin] with ρ hρ h₃ (hpos : 0 < ρ)
    unfold axis at hρ
    rw [h.deriv_zero.deriv,sub_zero,h₃,abs_mul,abs_of_pos hpos,abs_neg,
      abs_of_pos (by positivity : 0 < d*ρ^k),Real.mul_rpow hd.le (by positivity),
      ← Real.rpow_natCast_mul hpos.le] at hρ
    apply le_of_mul_le_mul_left _ hpos
    refine hρ.trans_eq ?_
    rw [show (k:ℝ)*γ = ((k:ℝ)*γ-1)+1 from (sub_add_cancel _ _).symm]
    rw [Real.rpow_add_one hpos.ne',add_sub_cancel_right]
    ring
  exact h.slope_negative.ne (abs_nonpos_iff.mp he)

theorem Data.optimal (h : Data k d f B) (hγ : (k:ℝ)⁻¹ < γ) :
    ¬ LocalHolder (deriv B) γ := by
  rintro ⟨C,_,U,hU,hu⟩
  apply h.no_point_bound hγ C
  filter_upwards [hU] with a ha
  simpa only [sub_zero] using hu _ ha _ (mem_of_mem_nhds hU)

theorem Data.no_second (h : Data k d f B) : ¬ DifferentiableAt ℝ (deriv B) 0 := by
  intro hd
  have hu := uniqueDiffWithinAt_Ioi (0:ℝ)
  have h₀ : HasDerivWithinAt (deriv B) 0 (Ioi 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq _
      h.deriv_zero.deriv
    filter_upwards [nhdsWithin_le_nhds h.response_near,self_mem_nhdsWithin] with i hi
      (hip : 0 < i)
    rw [hi,coordinate_off h.order h.scale hip.le,response,zero_mul]
  have h₁ : HasDerivAt (deriv B) 0 0 :=
    hd.hasDerivAt.congr_deriv ((hd.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
      (h₀.derivWithin hu))
  have he : axis k d 0 = 0 := by simp [axis,zero_pow h.order.ne']
  have h₂ : HasDerivAt (deriv B ∘ axis k d) 0 0 := by
    have hs : HasDerivAt (deriv B) 0 (axis k d 0) := by rw [he]; exact h₁
    exact (hs.comp 0 (axis_deriv k d 0)).congr_deriv (zero_mul _)
  have h₃ : HasDerivWithinAt (response k f) 0 (Ioi 0) 0 := by
    apply h₂.hasDerivWithinAt.congr_of_eventuallyEq
    · exact (h.response_left.mono fun _ hρ => hρ.symm)
    simp [response,he,h.deriv_zero.deriv]
  have h₄ : HasDerivAt (response k f) (slope k f 0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul h.slope_analytic.differentiableAt.hasDerivAt).congr_deriv
      (by ring)
  exact h.slope_negative.ne ((h₄.hasDerivWithinAt.derivWithin hu).symm.trans
    (h₃.derivWithin hu))

end Rotor.Edge
end
