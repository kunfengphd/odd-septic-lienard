import DTheorem

/-! A sequence of right excursions cannot end at a missing positive
return if the outgoing ordinates stay away from zero. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {x y : ℝ → ℝ} {t l r s d b k : ℝ}

theorem bound_shield (e : Excursion μ t x y l r) (he : b ≤ - y r)
    (hb : 0 < b) (hbd : b ≤ d) (hd : d < x 0) (hf : b ≤ force μ d)
    (hn : ∀ z ∈ Ioo 0 d, 0 ≤ force μ z) (hs : s ∈ Icc l r) :
    b ≤ x s + |y s| := by
  have hxs : 0 ≤ x s := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h,e.start]
    rcases hs.2.eq_or_lt with h'|h'
    · rw [h',e.finish]
    exact (e.positive s ⟨h,h'⟩).le
  rcases le_or_gt d (x s) with h|h
  · exact (hbd.trans h).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hp := hb.trans_le hbd
  rcases le_total s 0 with hj|hj
  · exact ((hf.trans (ascending e ⟨hs.1,hj⟩ h.le hd hp)).trans
      (le_abs_self _)).trans (le_add_of_nonneg_left hxs)
  have H := energy_down (μ := μ) (k := 0) (l := s) (r := r)
    (fun j hj' => e.ode j ⟨hs.1.trans hj'.1,hj'.2⟩)
    (fun j hj' => e.positive j ⟨hs.1.trans_lt hj'.1,hj'.2⟩)
    (fun j hj' => by
      rw [add_zero]
      exact hn _ ⟨e.positive j ⟨hs.1.trans_lt hj'.1,hj'.2⟩,
        (e.monotone_parts.2 ⟨hj,hs.2⟩ ⟨hj.trans hj'.1.le,hj'.2.le⟩ hj'.1).trans h⟩)
  have H' := H (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  simp only [e.finish,add_zero] at H'
  nlinarith [sq_abs (y s),abs_nonneg (y s),mul_nonneg hxs (abs_nonneg (y s))]


theorem bound_state (hp : live μ t) (he : b ≤ β μ t) (hb : 0 < b)
    (hbd : b ≤ d) (hd : d < Real.sqrt (2*t)) (hf : b ≤ force μ d)
    (hn : ∀ u ∈ Ioo 0 d, 0 ≤ force μ u) : separated μ.tail b (z0 μ t) := by
  intro s hs
  have e := hp.excursion
  have hm : s ∈ Icc (L μ t) (R μ t) := by
    constructor
    · by_contra! h
      exact (hs (L μ t) (by rw [uIcc_of_ge (h.trans e.left).le]; exact ⟨h.le,e.left.le⟩)).ne'
        e.start
    · by_contra! h
      exact (hs (R μ t) (by rw [uIcc_of_le (e.right.trans h).le]; exact ⟨e.right.le,h.le⟩)).ne'
        e.finish
  exact bound_shield e he hb hbd (by simpa only [Xp,state_zero,z0,peak] using hd) hf hn hm


theorem small_out (h : live μ t) (hd : Real.sqrt (2*t) < d)
    (hn : ∀ z ∈ Ioo 0 d, 0 < force μ z) :
    β μ t ^ 2 ≤ (Real.sqrt (2*t))^2 + force μ (Real.sqrt (2*t))^2 := by
  have e := h.excursion
  have h₁ : Xp μ 0 t = Real.sqrt (2*t) := by simp only [Xp,state_zero,z0,peak]
  have hp (j) (hj : j ∈ Ioo 0 (R μ t)) : 0 < Xp μ j t :=
    e.positive j ⟨e.left.trans hj.1,hj.2⟩
  have hu := energy_down (μ := μ) (x := fun j => Xp μ j t) (y := fun j => Yp μ j t)
    (k := 0) (l := 0) (r := R μ t) (fun j hj => h.ode ⟨e.left.le.trans hj.1,hj.2⟩)
    hp (fun j hj => by
      rw [add_zero]
      exact (hn _ ⟨hp _ hj, (e.monotone_parts.2 (left_mem_Icc.mpr e.right.le)
        (Ioo_subset_Icc_self hj) hj.1).trans (h₁.trans_lt hd)⟩).le)
  have hh := hu (left_mem_Icc.mpr e.right.le) (right_mem_Icc.mpr e.right.le) e.right.le
  change (-Yp μ (R μ t) t)^2 ≤ _
  simpa only [e.finish,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,e.turn,h₁,neg_sq] using hh

theorem positive_peak_limit (h : coeff μ) (hc : 0 < μ.c)
    {v : ℕ → ℝ} (hv : ∀ n, live μ (v n)) (ht : Tendsto v atTop (𝓝 t))
    (hb : 0 < b) (hβ : ∀ n, b ≤ β μ (v n)) : live μ t := by
  obtain ⟨D,hD,hf⟩ := h.cSweep.start _ hc
  change ∀ z ∈ Ioo 0 D, 0 < force μ z at hf
  have hx : Tendsto (fun n => Real.sqrt (2*v n)) atTop (𝓝 (Real.sqrt (2*t))) :=
    (ht.const_mul 2).sqrt
  have ht' : 0 < t := by
    have hu := ge_of_tendsto ht (Eventually.of_forall fun i => (hv i).hits.1.le)
    refine hu.lt_of_ne ?_
    intro he
    subst t
    simp only [mul_zero,Real.sqrt_zero] at hx
    have hc' : Continuous (force μ) := by
      simp only [funext (force_factored μ)]
      have hR := R_continuous μ.tail
      fun_prop
    have hz : force μ 0 = 0 := by simp [force_factored]
    have hh := (hx.pow 2).add ((hc'.continuousAt.tendsto.comp hx).pow 2)
    have hh' : b^2 ≤ (0:ℝ)^2 + (force μ 0)^2 := by
      apply ge_of_tendsto hh
      filter_upwards [hx.eventually (gt_mem_nhds hD)] with i hi
      exact (pow_le_pow_left₀ hb.le (hβ i) 2).trans (small_out (hv i) hi hf)
    rw [hz] at hh'
    nlinarith
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hD (Real.sqrt_pos.mpr (mul_pos two_pos ht')))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  have hp := hf _ ⟨hd,h₁⟩
  have hz : Tendsto (fun n => z0 μ (v n)) atTop (𝓝 (z0 μ t)) :=
    (peak_smooth (p := (knobs μ,t)) μ.tail ht').continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ht)
  apply live_of_separated ht' (lt_min hb (lt_min hd hp))
  intro hn
  obtain ⟨n,hn',hn''⟩ := ((hz.eventually hn).and (hx.eventually (lt_mem_nhds h₂))).exists
  apply hn'
  exact bound_state (hv n) ((min_le_left _ _).trans (hβ n)) (lt_min hb (lt_min hd hp))
    ((min_le_right _ _).trans (min_le_left _ _)) hn''
    ((min_le_right _ _).trans (min_le_right _ _))
    (fun z hz' => (hf _ ⟨hz'.1,hz'.2.trans h₁⟩).le)

end Rotor.DGlobal
end
