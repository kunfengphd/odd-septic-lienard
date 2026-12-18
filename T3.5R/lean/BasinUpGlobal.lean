import BasinUp
import CaptureExtend

/-! Forward completeness for the entire odd family.  A lower bound for
the polynomial force divided by x suffices, even for a negative linear
coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {u s t : ℝ} {x y : ℝ → ℝ}

theorem damping_floor (h : coeff μ) :
    ∃ K ≥ 0, ∀ z : ℝ, -(z * force μ z) ≤ K*z^2 := by
  obtain ⟨m,_,hm⟩ := h.profileC.minimizer
  refine ⟨|μ.ε*(HC μ m + μ.c)|,abs_nonneg _,?_⟩
  intro z
  have hk := (neg_le_abs (μ.ε*(HC μ m + μ.c)))
  have hv : force μ z = μ.ε * (z^1 * (HC μ (z^2) + μ.c)) := formC μ μ.c z
  rw [hv,pow_one]
  have hr := mul_le_mul_of_nonneg_left
    (add_le_add_left (hm _ (sq_nonneg z)) μ.c) μ.positive.le
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg z),
    mul_le_mul_of_nonneg_right hk (sq_nonneg z)]

def planarEnergy (z : ℝ × ℝ) := z.1^2 + z.2^2 + 1

theorem planar_norm (z : ℝ × ℝ) : ‖z‖ ≤ planarEnergy z := by
  simp only [planarEnergy,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [sq_nonneg (z.1+0.5),
    sq_nonneg (z.1-0.5),sq_nonneg (z.2+0.5),sq_nonneg (z.2-0.5)]

theorem forward_estimate {K : ℝ} (hK : 0 ≤ K) (hf : ∀ z, -(z*force μ z) ≤ K*z^2)
    {z : ℝ → ℝ × ℝ} {q : ℝ × ℝ} (ht : 0 ≤ t)
    (h : Shift.Path (field μ) 0 z q t) :
    planarEnergy (z t) ≤ Real.exp (2*K*t)*planarEnergy q := by
  let E := fun j => planarEnergy (z j)
  let D := fun j => -2 * ((z j).1*force μ (z j).1)
  let F := fun j : ℝ => Real.exp (-(2*K*j))
  have hd (i : ℝ) (hi : i ∈ Icc 0 t) :
      HasDerivAt (F*E) (F i*(-(2*K))*E i+F i*D i) i := by
    have hv := h.2 i hi
    simp only [Shift.Law,Pi.zero_apply,add_zero] at hv
    have he := solvesAt_of_vector hv
    have hE : HasDerivAt E (D i) i := by
      apply (((he.dx.pow 2).add (he.dy.pow 2)).add_const (1:ℝ)).congr_deriv
      simp only [D,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    have hF : HasDerivAt F (F i * (-(2*K))) i := by
      simpa only [F,mul_one,Pi.neg_apply] using (((hasDerivAt_id' i).const_mul (2*K)).neg).exp
    exact hF.mul hE
  have anti : AntitoneOn (F*E) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun i hi => (hd i hi).continuousAt.continuousWithinAt)
      (fun i hi => (hd i (interior_subset hi)).hasDerivWithinAt)
    intro i _
    have hh : D i ≤ 2*K*E i := by
      simp only [E,D,planarEnergy]
      linarith only [hf (z i).1,mul_nonneg hK (sq_nonneg (z i).2),hK]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ F i from (Real.exp_pos _).le)]
  have hm := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [Pi.mul_apply,F,E,mul_zero,neg_zero,Real.exp_zero,one_mul,h.1] at hm
  rw [Real.exp_neg,inv_mul_eq_div] at hm
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos _)]
  exact hm

theorem odd_forward (h : coeff μ) (x₀ y₀ : ℝ) :
    ∃ x y : ℝ → ℝ, x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t ≥ 0, SolvesAt μ x y t := by
  obtain ⟨K,hK,hf⟩ := damping_floor h
  have hest : Shift.Estimate (field μ) 0 (x₀,y₀) := by
    intro T _
    refine ⟨Real.exp (2*K*T)*planarEnergy (x₀,y₀),?_⟩
    intro t ht z hz
    rw [Pi.zero_apply,add_zero]
    apply (planar_norm _).trans
    apply (forward_estimate hK hf ht.1 hz).trans
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
      (by unfold planarEnergy; positivity)
  obtain ⟨z,hz⟩ := Shift.exists_all (field_C1 μ) (show Continuous (0 : ℝ → ℝ × ℝ)
    from continuous_const) hest
  refine ⟨fun i => (z i).1,fun i => (z i).2,?_,?_,?_⟩
  · exact congrArg Prod.fst (hz 0 le_rfl).1
  · exact congrArg Prod.snd (hz 0 le_rfl).1
  intro t ht
  have hv := (hz t ht).2 t (right_mem_Icc.mpr ht)
  simp only [Shift.Law,Pi.zero_apply,add_zero] at hv
  exact solvesAt_of_vector hv

end Rotor.DGlobal
end
