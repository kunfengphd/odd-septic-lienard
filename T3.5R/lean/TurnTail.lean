import TurnBounds

/-! The primitive removes the drift on the positive side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

def excess (V P : ℝ → ℝ) (z : ℝ) := V z - P z

namespace Arc

variable {B r R : ℝ} {V G P : ℝ → ℝ} (h : Arc V G P r B)
include h

theorem excess_cont : ContinuousOn (excess V P) (Icc 0 r) :=
  (h.cont.mono (Icc_subset_Icc (neg_nonpos.mpr h.rpos.le) le_rfl)).sub h.primitive

theorem excess_d {z : ℝ} (hz : z ∈ Ioo 0 r) :
    HasDerivAt (excess V P) (1/V z) z := by
  have hq : z ∈ Ioo (-r) r := ⟨(neg_nonpos.mpr h.rpos.le).trans_lt hz.1,hz.2⟩
  have hd := (h.ode z hq).sub (h.law z hz)
  rw [add_sub_cancel_right] at hd
  exact hd

theorem increases : MonotoneOn (excess V P) (Icc 0 r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) h.excess_cont
  · rw [interior_Icc]
    exact fun z hz => (h.excess_d hz).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro z hz
  rw [(h.excess_d hz).deriv]
  exact (one_div_pos.mpr (h.pos z ⟨(neg_nonpos.mpr h.rpos.le).trans_lt hz.1,hz.2⟩)).le

theorem lower (hR : 0 ≤ R) (hr : R ≤ r) : 1/(2*B) ≤ excess V P R := by
  have hn := h.increases (left_mem_Icc.mpr h.rpos.le) ⟨hR,hr⟩ hR
  rw [excess,h.initial,sub_zero] at hn
  exact h.zero_bound.trans hn

theorem quad (hR : 0 ≤ R) (hr : R ≤ r) : R^2/(2*B) ≤ V R := by
  have hB := h.Bpos
  have hc : Continuous (fun z : ℝ => z^2/(2*B)) := by fun_prop
  have hi := Icc_subset_Icc (neg_nonpos.mpr h.rpos.le) hr
  have hd : R^2/(2*B) - V R ≤ 0^2/(2*B) - V 0 := by
    apply decrease (f := fun z => z^2/(2*B) - V z) hR (hc.continuousOn.sub (h.cont.mono hi))
    intro z hz
    have hz' : z ∈ Ioo 0 r := ⟨hz.1,hz.2.trans_le hr⟩
    have hu : z ∈ Ioo (-r) r := ⟨(neg_nonpos.mpr h.rpos.le).trans_lt hz.1,hz'.2⟩
    refine ⟨_,(((hasDerivAt_id' z).pow 2).div_const (2*B)).sub (h.ode z hu),?_⟩
    norm_num
    have ht := h.right z hz'
    have he : 2*z/(2*B) = z/B := by field_simp
    linarith only [ht,he,inv_pos.mpr (h.pos z hu)]
  have hz := h.pos 0 ⟨neg_lt_zero.mpr h.rpos,h.rpos⟩
  norm_num at hd
  linarith

theorem tail (hR : 0 < R) (hr : R ≤ r) :
    excess V P r ≤ excess V P R + 2*B/R := by
  have hB := h.Bpos
  have hc : ContinuousOn (fun z => 2*B/z) (Icc R r) :=
    continuousOn_const.div continuousOn_id (fun _ hz => (hR.trans_le hz.1).ne')
  have hd : excess V P r + 2*B/r ≤ excess V P R + 2*B/R := by
    apply decrease (f := fun z => excess V P z + 2*B/z) hr
      ((h.excess_cont.mono (Icc_subset_Icc hR.le le_rfl)).add hc)
    intro z hz
    have hz' : z ∈ Ioo 0 r := ⟨hR.trans hz.1,hz.2⟩
    refine ⟨_,(h.excess_d hz').add
      ((hasDerivAt_const z (2*B)).div (hasDerivAt_id' z) hz'.1.ne'),?_⟩
    have h₁ := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hz'.1)
      (by positivity : 0 < 2*B)) (h.quad hz'.1.le hz'.2.le)
    rw [one_div (z^2/(2*B)),inv_div] at h₁
    simp only [zero_mul,mul_one,zero_sub,neg_div]
    linarith only [h₁]
  exact (le_add_of_nonneg_right (div_nonneg (by positivity) h.rpos.le)).trans hd

end Arc
end Rotor.Turn
end
