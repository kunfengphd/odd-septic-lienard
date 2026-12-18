import DShape
import DParameter

/-! Coercivity gives uniform exclusion at large peaks, an initial
positive interval and an attained strict upper bound for each fold. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {H : ℝ → ℝ} {ε x p : ℝ} {n : ℕ} {m : ℝ → Model}

def boundAt (H : ℝ → ℝ) (P : ℝ) :=
  ∃ z ≥ 0, (∀ y ≥ 0, H z ≤ H y) ∧ P < -H z

theorem Profile.minimizer (h : Profile H) :
    ∃ z ≥ 0, ∀ y ≥ 0, H z ≤ H y := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (h.grow.eventually_ge_atTop 0)
  have hd : 0 ≤ max D 0 := le_max_right _ _
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc 0 (max D 0)) ⟨0,left_mem_Icc.mpr hd⟩ h.cont.continuousOn
  refine ⟨z,hz.1,fun y hy => ?_⟩
  rcases le_total y (max D 0) with he|he
  · exact hm ⟨hy,he⟩
  exact (hm (left_mem_Icc.mpr hd)).trans (h.zero.trans_le (hD y ((le_max_left _ _).trans he)))

def shaped (m : ℝ → Model) (ε : ℝ) (H : ℝ → ℝ) (n : ℕ) :=
  ∀ p x : ℝ, force (m p) x = ε * (x^n * (H (x^2) + p))

theorem Profile.limit (h : Profile H) (he : 0 < ε) (hn : 0 < n)
    (hf : shaped m ε H n) (B : ℝ) :
    ∃ D > 0, ∀ x ≥ D, x + B < force (m 0) x := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.grow.eventually_ge_atTop ((2 + |B|)/ε))
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have hw := (div_le_iff₀ he).mp (hM (x^2) (hx₁.trans (by nlinarith)))
  have hh : x ≤ x^n := by simpa using (pow_le_pow_right₀ hx₂ (show 1 ≤ n from hn))
  rw [hf,add_zero,show ε * (x^n * H (x^2)) = x^n * (H (x^2) * ε) by ring]
  calc
    x + B < x * (2 + |B|) := by nlinarith [abs_nonneg B,le_abs_self B]
    _ ≤ _ := mul_le_mul hh hw (by positivity) (by positivity)

theorem Profile.force_floor (h : Profile H) (he : 0 < ε) (hn : 0 < n)
    (hf : shaped m ε H n) :
    ∃ B ≥ 0, ∀ x > 0, 0 ≤ force (m 0) x + B := by
  obtain ⟨D,hD,hf'⟩ := h.limit he hn hf 0
  have hc : Continuous (force (m 0)) := by
    rw [funext (hf 0)]
    exact continuous_const.mul ((continuous_id.pow _).mul
      ((h.cont.comp (continuous_id.pow _)).add continuous_const))
  obtain ⟨z,_,hm⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc 0 D) ⟨0,left_mem_Icc.mpr hD.le⟩ hc.continuousOn
  refine ⟨|force (m 0) z|,abs_nonneg _,fun x hx => ?_⟩
  rcases le_total x D with ha|ha
  · have hh : force (m 0) z ≤ force (m 0) x := hm ⟨hx.le,ha⟩
    linarith [neg_le_abs (force (m 0) z)]
  linarith [hf' x ha,abs_nonneg (force (m 0) z)]

theorem Profile.sweep (h : Profile H) (he : 0 < ε) (hn : 0 < n)
    (hf : shaped m ε H n) (ha : ∀ p, Admissible (m p))
    (hr : ∀ p ≥ 0, 0 ≤ (m p).c) (hz : (m 0).c = 0)
    (ht : ∀ p q, (m p).tail = (m q).tail)
    (hk : Continuous (fun p => knobs (m p)))
    (hd : ∀ p t, live (m p) t → 0 < deriv (fun u => E (m u) t) p) :
    Sweep m := by
  refine ⟨ha,hr,fun _ ht => live_of_zero (ha 0) hz ht,ht,hk,hd,?_,?_,?_,
    h.force_floor he hn hf,h.limit he hn hf⟩
  · intro p q hp x hx
    rw [hf,hf]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right hp _) (by positivity)) he.le
  · intro p hp
    have hc : Continuous (fun x : ℝ => H (x^2) + p) :=
      (h.cont.comp (continuous_id.pow _)).add continuous_const
    have h₀ : 0 < H (0^2) + p := by simpa [h.zero] using hp
    obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (lt_mem_nhds h₀))
    refine ⟨d,hd,fun x hx => ?_⟩
    have hs : 0 < H (x^2) + p := hd' (y := x) (by
      simpa only [Real.dist_eq,sub_zero,abs_of_pos hx.1] using hx.2)
    rw [hf]
    exact mul_pos he (mul_pos (pow_pos hx.1 _) hs)
  · obtain ⟨z,_,hm⟩ := h.minimizer
    refine ⟨|H z|+1,by positivity,fun x hx => ?_⟩
    have hs : 0 ≤ H (x^2) + (|H z|+1) := by linarith [hm (x^2) (sq_nonneg x),neg_le_abs (H z)]
    rw [hf]
    exact mul_nonneg he.le (mul_nonneg (pow_pos hx _).le hs)

theorem Profile.strict (h : Profile H) (he : 0 < ε) (hf : shaped m ε H n)
    (g : Sweep m) (hp : Fold m p) : boundAt H p := by
  obtain ⟨t,ht⟩ := hp.low
  obtain ⟨x,hx,hs⟩ := g.loss_at hp.1 ht
  obtain ⟨z,hz,hm⟩ := h.minimizer
  refine ⟨z,hz,hm,?_⟩
  rw [hf] at hs
  have hv := neg_of_mul_neg_right (neg_of_mul_neg_right hs he.le) (pow_pos hx.1 n).le
  linarith [hm (x^2) (sq_nonneg x)]

end Rotor.DGlobal
end
