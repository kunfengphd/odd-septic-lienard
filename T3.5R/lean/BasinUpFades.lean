import BasinUpHit
import BasinSplit

/-! Convergence of the continuous trajectory in the basin of zero.
A single sufficiently small section value suffices at each prescribed
accuracy. No assertion about accumulation of crossing times is needed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ} {s t d u : ℝ}

theorem local_dissipation (hf : ∀ z ∈ Ioo 0 d, 0 < force μ z) {z : ℝ} (hz : |z| < d) :
    0 ≤ z * force μ z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · rw [abs_of_neg h] at hz
    have hn := hf _ ⟨neg_pos.mpr h,hz⟩
    rw [force_odd] at hn
    exact mul_nonneg_of_nonpos_of_nonpos h.le (neg_pos.mp hn).le
  · rw [zero_mul]
  rw [abs_of_pos h] at hz
  exact mul_nonneg h.le (hf _ ⟨h,hz⟩).le

theorem local_confinement (hf : ∀ z ∈ Ioo 0 d, 0 < force μ z)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hs : 0 ≤ s) (st : s ≤ t)
    (hx : x s = 0) (hy : |y s| < d) : |x t| < d ∧ |y t| < d := by
  let E := fun i => x i ^ 2 + y i ^ 2
  have start : E s < d^2 := by
    norm_num [E,hx]
    nlinarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2]
  have small (i) (he : E i < d^2) : |x i| < d ∧ |y i| < d := by
    have hd := (abs_nonneg _).trans_lt hy
    simp only [E] at he
    simp only [abs_lt]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith [sq_nonneg (x i),sq_nonneg (y i)]
  apply small
  by_contra! bad
  have hD (j : ℝ) (hj : 0 ≤ j) := ((ode j hj).dx.pow 2).fun_add ((ode j hj).dy.pow 2)
  have hc : ContinuousOn E (Icc s t) := fun j hj =>
    (hD j (hs.trans hj.1)).continuousAt.continuousWithinAt
  obtain ⟨r,hr⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc
    (d^2)).exists_isLeast ⟨t,right_mem_Icc.mpr st,bad⟩
  obtain ⟨sr,rt⟩ := hr.1.1
  have hm : AntitoneOn E (Icc s r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono (Icc_subset_Icc le_rfl rt))
    · exact fun j hj => (hD j (hs.trans (interior_subset hj).1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro j hj
    have h₁ : E j < d^2 := lt_of_not_ge fun he => hj.2.not_ge
      (hr.2 ⟨⟨hj.1.le,hj.2.le.trans rt⟩,he⟩)
    have h₂ := local_dissipation hf (small j h₁).1
    have hd := (hD j (hs.trans hj.1.le)).deriv
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
    unfold E
    rw [hd]
    linarith only [h₂]
  exact start.not_ge (hr.1.2.trans (hm (left_mem_Icc.mpr sr) (right_mem_Icc.mpr sr) sr))

theorem keeps_zero (h : coeff μ) (hc : 0 < μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0) (hy : |y 0| = u)
    (hu : 0 < u) (hn : Keeps μ u 0) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨d,hd,hf⟩ := h.cSweep.start _ hc
  have weak (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, |x t| < ε ∧ |y t| < ε := by
    let r := min d ε
    have hr : 0 < r := lt_min hd hε
    obtain ⟨n,hn'⟩ := (hn.2.eventually (gt_mem_nhds hr)).exists
    obtain ⟨_,s,hs,h₁,h₂⟩ := actual_visits ode hx hy hu n (fun k _ => hn.1 k)
    have hf' : ∀ z ∈ Ioo 0 r, 0 < force μ z :=
      fun z hz => hf z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
    filter_upwards [eventually_ge_atTop s] with t ht
    obtain ⟨h₃,h₄⟩ := local_confinement hf' ode hs ht h₁ (h₂.trans_lt hn')
    exact ⟨h₃.trans_le (min_le_right _ _),h₄.trans_le (min_le_right _ _)⟩
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [weak ε hε] with t ht
    rw [Real.dist_eq,sub_zero]
    exact ht.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [weak ε hε] with t ht
  rw [Real.dist_eq,sub_zero]
  exact ht.2

theorem fades_zero (h : coeff μ) (hc : 0 < μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0) (hy : |y 0| = u)
    (hu : 0 < u) (hf : Fades μ u) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) :=
  hf.elim (ends_zero h hc.le ode hx hy hu) (keeps_zero h hc ode hx hy hu)

end Rotor.DGlobal
end
