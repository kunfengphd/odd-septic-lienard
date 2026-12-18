import CaptureEnergy
import CaptureExtend
import Enclosure

/-! Forward completeness for the autonomous planar corner equations.
Only a global lower bound on damping and the input magnitude enter the
energy estimate. No numerical interval certificate enters this file. -/
open Set
noncomputable section
namespace Rotor.Trap
open Rotor.Enclosure

variable {a b c U t : ℝ} {q : ℝ × ℝ} {z : ℝ → ℝ × ℝ}

def field (a b c U : ℝ) (z : ℝ × ℝ) := (z.2,accel a b c U z.1 z.2)

theorem field_smooth (a b c U : ℝ) : ContDiff ℝ 1 (field a b c U) := by
  unfold field accel
  fun_prop

def normE (z : ℝ × ℝ) := z.1^2+z.2^2+1

theorem normE_bound (q : ℝ × ℝ) : ‖q‖ ≤ normE q := by
  simp only [normE,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [sq_nonneg (q.1+0.5),
    sq_nonneg (q.1-0.5),sq_nonneg (q.2+0.5),sq_nonneg (q.2-0.5)]

theorem field_split (h : Shift.Law (field a b c U) 0 z t) :
    HasDerivAt (fun j => (z j).1) (z t).2 t ∧
    HasDerivAt (fun j => (z j).2) (accel a b c U (z t).1 (z t).2) t := by
  simp only [Shift.Law,Pi.zero_apply,add_zero] at h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

theorem field_rate (p : Box a b c) (hU : |U| ≤ 0.007) (x v : ℝ) :
    2*x*v+2*v*accel a b c U x v ≤ 7*(x^2+v^2+1) := by
  have hl := mul_le_mul_of_nonneg_right (damp_lower p x) (sq_nonneg v)
  unfold damp at hl
  have hu := abs_le.mp hU
  have usq : U^2 ≤ 1 := by nlinarith
  unfold accel
  linarith only [hl,usq,sq_nonneg (v-U),sq_nonneg v,sq_nonneg x]

theorem field_bound (p : Box a b c) (hU : |U| ≤ 0.007)
    (h : Shift.Path (field a b c U) 0 z q t) (ht : 0 ≤ t) :
    normE (z t) ≤ Real.exp (7*t) * normE q := by
  let E := fun i => normE (z i)
  let D := fun i => 2*(z i).1*(z i).2+2*(z i).2*accel a b c U (z i).1 (z i).2
  let F := fun i : ℝ => Real.exp (-(7*i))
  have hd (i : ℝ) (hi : i ∈ Icc 0 t) :
      HasDerivAt (F*E) (F i*(-7)*E i+F i*D i) i := by
    obtain ⟨hx,hv⟩ := field_split (h.2 i hi)
    have hE : HasDerivAt E (D i) i := by
      simpa only [E,D,normE,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
        using (((hx.pow 2).add (hv.pow 2)).add_const (1:ℝ))
    have hF : HasDerivAt F (F i * (-7)) i := by
      simpa only [F,mul_one,Pi.neg_apply] using (((hasDerivAt_id' i).const_mul (7:ℝ)).neg).exp
    exact hF.mul hE
  have anti : AntitoneOn (F*E) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun i hi => (hd i hi).continuousAt.continuousWithinAt)
      (fun i hi => (hd i (interior_subset hi)).hasDerivWithinAt)
    intro i _
    have hh : D i ≤ 7*E i := field_rate p hU _ _
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ F i from (Real.exp_pos _).le)]
  have hm := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [Pi.mul_apply,F,E,mul_zero,neg_zero,Real.exp_zero,one_mul,h.1] at hm
  rw [Real.exp_neg,inv_mul_eq_div] at hm
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos _)]
  exact hm

theorem field_estimate (p : Box a b c) (hU : |U| ≤ 0.007) (q : ℝ × ℝ) :
    Shift.Estimate (field a b c U) 0 q := by
  intro T _
  refine ⟨Real.exp (7*T)*normE q,?_⟩
  intro t ht z h
  rw [Pi.zero_apply,add_zero]
  exact (normE_bound _).trans ((field_bound p hU h ht.1).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
      (by unfold normE; positivity)))

theorem corner_global (p : Box a b c) (hU : |U| ≤ 0.007) (x₀ v₀ : ℝ) :
    ∃ x v : ℝ → ℝ, x 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t ≥ 0, Arc x v (accel a b c U) t := by
  obtain ⟨z,hz⟩ := Shift.exists_all (field_smooth a b c U)
    (show Continuous (0 : ℝ → ℝ × ℝ) from continuous_const) (field_estimate p hU (x₀,v₀))
  refine ⟨fun i => (z i).1,fun i => (z i).2,?_,?_,?_⟩
  · exact congrArg Prod.fst (hz 0 le_rfl).1
  · exact congrArg Prod.snd (hz 0 le_rfl).1
  intro t ht
  exact ⟨fun i hi => (field_split ((hz t ht).2 i hi)).1.continuousAt.continuousWithinAt,
    fun i hi => (field_split ((hz t ht).2 i hi)).2.continuousAt.continuousWithinAt,
    fun i hi => (field_split ((hz t ht).2 i (Ioo_subset_Icc_self hi))).1,
    fun i hi => (field_split ((hz t ht).2 i (Ioo_subset_Icc_self hi))).2⟩

end Rotor.Trap
end
