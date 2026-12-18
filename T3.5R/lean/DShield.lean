import OddBifurcation

/-! Energy estimates on right excursions.  A nonpositive displacement
gives a uniform exclusion of a neighborhood of the equilibrium when the
force is positive on an initial interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ} {t l r s d b k : ℝ}

theorem energy_down (h : ∀ j ∈ Icc l r, SolvesAt μ x y j)
    (hx : ∀ j ∈ Ioo l r, 0 < x j) (hf : ∀ j ∈ Ioo l r, 0 ≤ force μ (x j) + k) :
    AntitoneOn (fun j => x j ^ 2 + (y j + k) ^ 2) (Icc l r) := by
  have H (j : ℝ) (hj : j ∈ Icc l r) := ((h j hj).dx.pow 2).fun_add
    (((h j hj).dy.add_const k).pow 2)
  apply antitoneOn_of_deriv_nonpos (convex_Icc l r)
    (fun _ hj => (H _ hj).continuousAt.continuousWithinAt)
  · exact fun _ hj => (H _ (interior_subset hj)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro j hj
  change deriv (fun u => x u ^ 2 + (y u + k) ^ 2) j ≤ 0
  have h' := (H j (Ioo_subset_Icc_self hj)).deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at h'
  rw [h']
  nlinarith only [mul_nonneg (hx j hj).le (hf j hj)]

theorem ascending (e : Excursion μ t x y l r) (hs : s ∈ Icc l 0)
    (h₁ : x s ≤ d) (h₂ : d < x 0) (hd : 0 < d) : force μ d ≤ y s := by
  have sub : Icc s 0 ⊆ Icc l r := Icc_subset_Icc hs.1 e.right.le
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc hs.2
    (show ContinuousOn x (Icc s 0) from fun u hu =>
      (e.ode u (sub hu)).dx.continuousAt.continuousWithinAt)
    (show d ∈ Icc (x s) (x 0) from ⟨h₁,h₂.le⟩)
  have hl : l < j := (sub hj).1.lt_of_ne (by rintro rfl; rw [e.start] at he; exact hd.ne he)
  have hr : j < 0 := hj.2.lt_of_ne (by rintro rfl; exact h₂.ne he.symm)
  have h : 0 ≤ deriv x j := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hl hr)]
    exact e.monotone_parts.1.monotoneOn.derivWithin_nonneg
  rw [(e.ode j (sub hj)).dx.deriv,he] at h
  exact (sub_nonneg.mp h).trans (e.ordinate_anti.antitoneOn (sub (left_mem_Icc.mpr hs.2))
    (sub hj) hj.1)

theorem shield (e : Excursion μ t x y l r) (he : y l ^ 2 ≤ y r ^ 2)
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
  have hy := hf.trans (ascending e (left_mem_Icc.mpr e.left.le)
    (e.start.trans_le hp.le) hd hp)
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

theorem arrive {β : OddBarrier.Law} (hd : 0 < d) (hu : 0 < b)
    (h : ∀ {x y : ℝ → ℝ} {s : ℝ}, OddBarrier.Run β x y s → x 0 = d →
      b ≤ x s + |y s|) : OddBarrier.Arrives β d := by
  obtain ⟨q,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.le)
    β.smooth.continuous.continuousOn
  let M := β q - 1
  let K := Icc 0 d ×ˢ Icc (M-d^2) (β d)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have gc : Continuous (fun y : ℝ => b - |y|) := by fun_prop
  obtain ⟨δ,hδ,H⟩ := OddBarrier.negative_speed (A := d) (B := β d) (M := M-d^2)
    gc (by simpa using hu) β
  apply OddBarrier.finite_arrival (v := (d+β d-(M-d^2))/δ) hk hd
  intro x y s w hx
  have hy : y 0 = β d := by rw [w.turn,hx]
  have hm (z) (hz : z ∈ Icc 0 (x 0)) : M + 1 ≤ β z := by
    rw [hx] at hz
    unfold M
    rw [sub_add_cancel]
    exact hmin hz
  have hb (p) (hp : p ∈ Icc 0 s) : (x p,y p) ∈ K := by
    have hb' := (w.restrict hp).bounds hm
    rw [hx,hy] at hb'
    exact hb'
  have he := hb s (right_mem_Icc.mpr w.time)
  refine ⟨he,?_⟩
  have ht := w.deadline hδ (show M-d^2 ≤ y s from he.2.1)
    (fun p hp => H _ (hb _ hp) (sub_le_iff_le_add.mpr (h (w.restrict hp) hx)) (w.velocity hp))
  rwa [hx,hy] at ht

end Rotor.DGlobal
end
