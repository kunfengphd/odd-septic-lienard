import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Estimates on a normalized turning layer. The entry may be zero.
Only interior derivatives are required. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {a b B r R : ℝ} {V G P : ℝ → ℝ}

theorem barrier {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hd : ∀ z ∈ Ioo a b, 0 ≤ f z →
      ∃ d, HasDerivAt f d z ∧ d ≤ 0) : f b ≤ 0 := by
  by_contra! hb
  obtain ⟨l,hl⟩ := (hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc 0).exists_isGreatest ⟨a,⟨le_rfl,hab⟩,ha⟩
  have hal : a ≤ l := hl.1.1.1
  have hlb : l ≤ b := hl.1.1.2
  have hel : f l ≤ 0 := hl.1.2
  have hd' : ∀ z ∈ interior (Icc l b), ∃ d, HasDerivAt f d z ∧ d ≤ 0 := by
    intro z hz
    rw [interior_Icc] at hz
    apply hd z ⟨hal.trans_lt hz.1,hz.2⟩
    by_contra! h
    exact hz.1.not_ge (hl.2 ⟨⟨hal.trans hz.1.le,hz.2.le⟩,h.le⟩)
  have m : AntitoneOn f (Icc l b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc l b) (hc.mono (Icc_subset_Icc hal le_rfl))
      (fun z hz => (hd' z hz).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hd' z hz).choose_spec.1.deriv.trans_le (hd' z hz).choose_spec.2)
  exact hb.not_ge ((m (left_mem_Icc.mpr hlb) (right_mem_Icc.mpr hlb) hlb).trans hel)

theorem decrease {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, ∃ d, HasDerivAt f d z ∧ d ≤ 0) : f b ≤ f a := by
  apply sub_nonpos.mp
  apply barrier (f := fun z => f z - f a) hab (hc.sub continuousOn_const) (sub_self _).le
  intro z hz _
  obtain ⟨d,h,he⟩ := hd z hz
  exact ⟨_,h.sub_const _,he⟩

structure Arc (V G P : ℝ → ℝ) (r B : ℝ) : Prop where
  length : 1 ≤ r
  bound : 1 ≤ B
  cont : ContinuousOn V (Icc (-r) r)
  primitive : ContinuousOn P (Icc 0 r)
  start : 0 ≤ V (-r) ∧ V (-r) ≤ B/r
  pos : ∀ z ∈ Ioo (-r) r, 0 < V z
  ode : ∀ z ∈ Ioo (-r) r, HasDerivAt V (1/V z + G z) z
  initial : P 0 = 0
  law : ∀ z ∈ Ioo 0 r, HasDerivAt P (G z) z
  left : ∀ z ∈ Ioo (-r) 0, G z ≤ z/B
  floorG : ∀ z ∈ Ioo (-1) 0, -B ≤ G z
  right : ∀ z ∈ Ioo 0 r, z/B ≤ G z

namespace Arc

variable (h : Arc V G P r B)
include h

theorem Bpos : 0 < B := zero_lt_one.trans_le h.bound

theorem rpos : 0 < r := zero_lt_one.trans_le h.length

theorem left_bound (hR : 0 < R) (hr : R ≤ r) : V (-R) ≤ B/R := by
  have hB := h.Bpos
  have ht : -r ≤ -R := neg_le_neg hr
  apply sub_nonpos.mp
  apply barrier (f := fun z => V z - B/R) ht
    ((h.cont.mono (Icc_subset_Icc le_rfl (by linarith : -R ≤ r))).sub continuousOn_const)
    (sub_nonpos.mpr (h.start.2.trans (div_le_div_of_nonneg_left hB.le hR hr)))
  intro z hz hz'
  have hz₀ : z ∈ Ioo (-r) 0 := ⟨hz.1,by linarith [hz.2]⟩
  have hi : z ∈ Ioo (-r) r := ⟨hz.1,hz₀.2.trans h.rpos⟩
  refine ⟨_,(h.ode z hi).sub_const _,?_⟩
  have ho := one_div_le_one_div_of_le (by positivity : 0 < B/R) (sub_nonneg.mp hz')
  rw [one_div (B/R),inv_div] at ho
  have hz'₁ := div_le_div_of_nonneg_right hz.2.le hB.le
  rw [neg_div] at hz'₁
  linarith only [ho,hz'₁,h.left z hz₀]

theorem zero_bound : 1/(2*B) ≤ V 0 := by
  have hB := h.Bpos
  have hi : Icc (-1:ℝ) 0 ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg h.length) h.rpos.le
  have hs : 0 ≤ V (-1) := by
    rcases h.length.eq_or_lt with h₁|h₁
    · rw [h₁]
      exact h.start.1
    exact (h.pos _ ⟨neg_lt_neg h₁,by linarith [h.rpos]⟩).le
  have hc : Continuous (fun z : ℝ => (z+1)/(2*B)) := by fun_prop
  have hb : (0+1)/(2*B) - V 0 ≤ 0 := by
    apply barrier (f := fun z => (z+1)/(2*B)-V z) (by norm_num : (-1:ℝ) ≤ 0)
      (hc.continuousOn.sub (h.cont.mono hi)) (by simpa using hs)
    intro z hz hv
    have hq : z ∈ Ioo (-r) r := ⟨(neg_le_neg h.length).trans_lt hz.1,hz.2.trans h.rpos⟩
    refine ⟨_,(((hasDerivAt_id' z).add_const 1).div_const (2*B)).sub (h.ode z hq),?_⟩
    have hv' := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (sub_nonneg.mp hv)
    have hl : 2*B ≤ 1/V z := (le_div_iff₀ (h.pos z hq)).mpr (by linarith [hz.2])
    have hu : 1/(2*B) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [h.bound])
    linarith only [hl,hu,h.floorG z hz,h.bound]
  simpa using sub_nonpos.mp hb

end Arc
end Rotor.Turn
end
