import TurnWall
import DShield

/-! A negative value of the signed balance with a margin larger than
the peak radius gives a genuine two-hit trajectory and negative energy
displacement. The two-hit domain is proved here, not assumed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn
open OddOrbit AnalyticFlow

variable {μ : Model} {t U V r u v : ℝ}

theorem arrive_at_negative {β : OddBarrier.Law} (hr : 0 < r)
    (hv : v ∈ Ioc 0 r) (hn : β v < 0) : OddBarrier.Arrives β r := by
  apply DGlobal.arrive hr (lt_min hv.1 (neg_pos.mpr hn))
  intro x y s h he
  have hs := right_mem_Icc.mpr h.time
  have hp := h.pos s hs
  rcases le_total v (x s) with h₁|h₁
  · exact (min_le_left _ _).trans (h₁.trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hc : ContinuousOn x (Icc 0 s) :=
    fun p hq => (h.sol p hq).dx.continuousAt.continuousWithinAt
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' h.time hc
    (show v ∈ Icc (x s) (x 0) from ⟨h₁,he.symm ▸ hv.2⟩)
  have ht := h.falling hw hs hw.2
  have hk := h.velocity hw
  rw [hw'] at hk
  exact (min_le_right _ _).trans (by linarith only [ht,hk,hp,neg_le_abs (y s)])

theorem sign_change_live (ht : 0 < t) (hv : v ∈ Ioc 0 (Real.sqrt (2*t)))
    (hu : u ∈ Ioc 0 (Real.sqrt (2*t))) (hn : force μ v < 0) (hp : 0 < force μ u) :
    live μ t := by
  have hr := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  apply live_of_shots ht
  · exact arrive_at_negative hr hv hn
  exact arrive_at_negative hr hu (neg_neg_of_pos hp)

theorem wall_error (hp : live μ t) (hu : IsGreatest (phi μ '' Icc 0 t) U)
    (hv : IsLeast (phi μ '' Icc 0 t) V) :
    |displacement μ.tail (knobs μ,t) - (U+V)| ≤ Real.sqrt (2*t) := by
  obtain ⟨ha,hb,hc,hd⟩ := wall hp hu hv
  rw [hp.axis.1] at ha hb
  rw [hp.axis.2] at hc hd
  rw [(endpoints hp).2.2.2.2,abs_le]
  constructor <;> linarith

theorem strong_test (ht : 0 < t) (hv : v ∈ Ioc 0 (Real.sqrt (2*t)))
    (hu : u ∈ Ioc 0 (Real.sqrt (2*t))) (hp : 0 < force μ u)
    (hb : ∀ x ∈ Icc 0 (Real.sqrt (2*t)), force μ x ≤ U)
    (hn : force μ v + U + Real.sqrt (2*t) < 0) :
    live μ t ∧ energy μ.tail (knobs μ,t) < 0 := by
  have h₀ := hb u ⟨hu.1.le,hu.2⟩
  have he := sign_change_live ht hv hu (by linarith [Real.sqrt_nonneg (2*t)] : force μ v < 0) hp
  obtain ⟨M,m,hM,hm,_⟩ := wall_exists he
  have h₁ : M ≤ U := by
    obtain ⟨x,hx,hq⟩ := hM.1
    rw [← hq]
    exact hb _ ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (by linarith [hx.2])⟩
  have h₂ : m ≤ force μ v := by
    apply hm.2
    refine ⟨v^2/2,⟨by positivity,?_⟩,phi_at_right hv.1.le⟩
    have hs := pow_le_pow_left₀ hv.1.le hv.2 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*t)] at hs
    linarith
  exact ⟨he,(energy_neg_iff he).mpr (by linarith only [h₁,h₂,hn,(abs_le.mp
    (wall_error he hM hm)).2])⟩

end Rotor.Turn
end
