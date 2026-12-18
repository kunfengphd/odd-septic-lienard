import TurnTail

/-! A compact-interval comparison and a common tail bound suffice for
the universal constant. No entire solution is used as input. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

def Close (G : ℝ → ℝ) (R δ : ℝ) := ∀ z ∈ Icc (-R) R, |G z - z| ≤ δ

namespace Arc

variable {B C r s R δ : ℝ} {V G P W H Q : ℝ → ℝ}
variable (h : Arc V G P r B) (k : Arc W H Q s C)
include h k

theorem difference (hR : 0 < R) (hr : R < r) (hs : R < s)
    (hd : 0 ≤ δ) (hg : Close G R δ) (hh : Close H R δ) :
    V R - W R ≤ B/R + 4*R*δ := by
  have hab : -R ≤ R := by linarith
  have hc : Continuous (fun z : ℝ => B/R + 2*δ*(z+R)) := by fun_prop
  have ht : V R - W R - (B/R + 2*δ*(R+R)) ≤ 0 := by
    apply barrier (f := fun z => V z - W z - (B/R + 2*δ*(z+R))) hab
      (((h.cont.mono (Icc_subset_Icc (neg_le_neg hr.le) hr.le)).sub
        (k.cont.mono (Icc_subset_Icc (neg_le_neg hs.le) hs.le))).sub hc.continuousOn)
    · have hp := k.pos (-R) ⟨neg_lt_neg hs,hab.trans_lt hs⟩
      linarith only [h.left_bound hR hr.le,hp]
    intro z hz he
    have h₁ : z ∈ Ioo (-r) r := ⟨(neg_lt_neg hr).trans hz.1,hz.2.trans hr⟩
    have h₂ : z ∈ Ioo (-s) s := ⟨(neg_lt_neg hs).trans hz.1,hz.2.trans hs⟩
    have hb := h.Bpos
    have hp : 0 ≤ z+R := by linarith [hz.1]
    have hv : W z ≤ V z := by linarith only [he,show 0 ≤ B/R + 2*δ*(z+R) by positivity]
    refine ⟨_,((h.ode z h₁).sub (k.ode z h₂)).sub
      ((((hasDerivAt_id' z).add_const R).const_mul (2*δ)).const_add (B/R)),?_⟩
    linarith only [one_div_le_one_div_of_le (k.pos z h₂) hv,
      (abs_le.mp (hg z (Ioo_subset_Icc_self hz))).2,
      (abs_le.mp (hh z (Ioo_subset_Icc_self hz))).1]
  linarith only [ht]

theorem compare (hR : 0 < R) (hr : R < r) (hs : R < s)
    (hd : 0 ≤ δ) (hg : Close G R δ) (hh : Close H R δ) :
    excess V P r - excess W Q s ≤ 3*B/R + 6*R*δ := by
  have hc : Continuous (fun z : ℝ => 2*δ*z) := by fun_prop
  have ht : Q R - P R - 2*δ*R ≤ 0 := by
    apply barrier (f := fun z => Q z - P z - 2*δ*z) hR.le
      (((k.primitive.mono (Icc_subset_Icc le_rfl hs.le)).sub
        (h.primitive.mono (Icc_subset_Icc le_rfl hr.le))).sub hc.continuousOn)
    · simp [h.initial,k.initial]
    intro z hz _
    have hz' : z ∈ Icc (-R) R := ⟨(neg_nonpos.mpr hR.le).trans hz.1.le,hz.2.le⟩
    refine ⟨_,((k.law z ⟨hz.1,hz.2.trans hs⟩).sub
      (h.law z ⟨hz.1,hz.2.trans hr⟩)).sub ((hasDerivAt_id' z).const_mul (2*δ)),?_⟩
    linarith only [(abs_le.mp (hh z hz')).2,(abs_le.mp (hg z hz')).1]
  have ha := h.tail hR hr.le
  have hb := k.increases ⟨hR.le,hs.le⟩ (right_mem_Icc.mpr k.rpos.le) hs.le
  have hq := h.difference k hR hr hs hd hg hh
  unfold excess at *
  simp only [div_eq_mul_inv] at ha hq ⊢
  linarith only [ht,ha,hb,hq]

end Arc
end Rotor.Turn
end
