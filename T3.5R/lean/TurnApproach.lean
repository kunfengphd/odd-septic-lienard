import TurnBounds

/-! Entry before the turning layer and transport from its exit to the
axis. The drift need not retain its sign after the exit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {a b E m L d : ℝ} {X P g : ℝ → ℝ}

theorem entry_bound (hab : a ≤ b) (hE : 0 < E) (hm : 0 < m) (hL : 0 ≤ L)
    (hlarge : 2*L ≤ E*m) (hc : ContinuousOn X (Icc a b)) (ha : X a ≤ L*(b-a))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt X (1/X z + E*g z) z ∧ g z ≤ -m) :
    X b ≤ (2/m)/E := by
  have hp : 0 < (2/m)/E := by positivity
  have hu : Continuous (fun z => (2/m)/E + L*(b-z)) := by fun_prop
  have hh : X b - ((2/m)/E + L*(b-b)) ≤ 0 := by
    apply barrier (f := fun z => X z - ((2/m)/E + L*(b-z))) hab
      (hc.sub hu.continuousOn) (by linarith)
    intro z hz hr
    have hx : (2/m)/E ≤ X z := by linarith [mul_nonneg hL (sub_nonneg.mpr hz.2.le)]
    obtain ⟨hd',hg⟩ := hd z hz
    have hi := one_div_le_one_div_of_le hp hx
    rw [show 1 / ((2/m)/E) = E*m/2 by field_simp] at hi
    refine ⟨_,hd'.sub ((((hasDerivAt_id' z).const_sub b).const_mul L).const_add ((2/m)/E)),?_⟩
    linarith only [hi,hlarge,mul_le_mul_of_nonneg_left hg hE.le]
  simpa using sub_nonpos.mp hh

structure Exit (X P : ℝ → ℝ) (a b E : ℝ) : Prop where
  order : a ≤ b
  drift : ∀ z ∈ Icc a b, P a ≤ P z
  cont : ContinuousOn (fun z => X z-E*P z) (Icc a b)
  positive : ∀ z ∈ Ioo a b, 0 < X z
  eqn : ∀ z ∈ Ioo a b, HasDerivAt (fun t => X t-E*P t) (1/X z) z

theorem Exit.bound (h : Exit X P a b E) (hE : 0 < E) (hd : 0 < d) (ha : d*E ≤ X a) :
    0 ≤ (X b-E*P b) - (X a-E*P a) ∧
    (X b-E*P b) - (X a-E*P a) ≤ (b-a)/(d*E) := by
  have hm : MonotoneOn (fun z => X z-E*P z) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) h.cont
    · rw [interior_Icc]
      exact fun z hz => (h.eqn z hz).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz
    rw [(h.eqn z hz).deriv]
    exact (one_div_pos.mpr (h.positive z hz)).le
  have hh := h.order
  refine ⟨sub_nonneg.mpr (hm (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh),?_⟩
  have ht : X b-E*P b-b/(d*E) ≤ X a-E*P a-a/(d*E) := by
    apply decrease (f := fun z => X z-E*P z-z/(d*E)) hh
      (h.cont.sub (continuous_id.div_const _).continuousOn)
    intro z hz
    have hx : d*E ≤ X z := by
      have ht := hm (left_mem_Icc.mpr hh) (Ioo_subset_Icc_self hz) hz.1.le
      dsimp only at ht
      linarith only [ha,ht,mul_le_mul_of_nonneg_left
        (h.drift z (Ioo_subset_Icc_self hz)) hE.le]
    exact ⟨_,(h.eqn z hz).sub ((hasDerivAt_id' z).div_const (d*E)),
      sub_nonpos.mpr (one_div_le_one_div_of_le (mul_pos hd hE) hx)⟩
  rw [sub_div]
  linarith only [ht]

end Rotor.Turn
end
