module
public import Heights

@[expose] public section
/-!
# Weak damping on fixed positive peak levels

Since (x²+y²)' = 2εF(x)y' and y decreases, a bound on εF gives
a uniform energy estimate in terms of the ordinate drop alone.
The resulting lower energy bound acts as a barrier near the origin,
and the positive-time escape theorem then applies on both sides.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c t l r s u v w z : ℝ} {x y X Y : ℝ → ℝ}

variable {A η ρ σ : ℝ}

theorem small_force (a b c A : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ Icc 0 A, |ε * F a b c z| ≤ η := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro z _
  have hc : ContinuousAt (fun p : ℝ × ℝ => |p.1 * F a b c p.2|) (0,z) := by
    unfold F; fun_prop
  exact hc.eventually (eventually_le_nhds (by simpa using hη))

/-- Each sign gives an upper estimate by a monotone energy functional. -/
theorem Run.energy_side (h : Run ε a b c x y r)
    (hb : ∀ z ∈ Icc 0 (x 0), -η ≤ σ * (ε * F a b c z)) :
    σ * (x r ^ 2 + y r ^ 2 - (x 0 ^ 2 + y 0 ^ 2)) ≤ 2 * η * (y 0 - y r) := by
  let g := fun p => σ * (x p ^ 2 + y p ^ 2) + 2 * η * y p
  have dg (p) (hp : p ∈ Icc 0 r) :
      HasDerivAt g (-2 * x p * (σ * (ε * F a b c (x p)) + η)) p := by
    have d := h.sol p hp
    convert! ((((d.dx.pow 2).fun_add (d.dy.pow 2)).const_mul σ).fun_add
      (d.dy.const_mul (2*η))) using 1
    norm_num
    ring
  have hg : AntitoneOn g (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun p hp => (dg p hp).continuousAt.continuousWithinAt)
    · exact fun p hp => (dg p (interior_subset hp)).differentiableAt.differentiableWithinAt
    · intro p hp
      have hi := interior_subset hp
      have hx := h.pos p hi
      rw [(dg p hi).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [hb (x p) ⟨hx.le,h.le_peak hi⟩])
  have he := hg (left_mem_Icc.mpr h.time) (right_mem_Icc.mpr h.time) h.time
  unfold g at he
  linarith

theorem Run.energy (h : Run ε a b c x y r) (hη : η ≤ 1)
    (hb : ∀ z ∈ Icc 0 (x 0), |ε * F a b c z| ≤ η) :
    |x r ^ 2 + y r ^ 2 - x 0 ^ 2| ≤ η * (7 + 2 * x 0 ^ 2) := by
  have hx₀ := h.pos _ (left_mem_Icc.mpr h.time)
  have hy₀ : |y 0| ≤ η := by
    rw [h.turn]
    exact hb _ (right_mem_Icc.mpr hx₀.le)
  have hη₀ := (abs_nonneg _).trans hy₀
  have hy₂ : y 0 ^ 2 ≤ η := by nlinarith [abs_le.mp hy₀, sq_abs (y 0)]
  have hp := h.energy_side (σ := 1) (η := η)
    (fun z hz => by simpa using (abs_le.mp (hb z hz)).1)
  have hn := h.energy_side (σ := -1) (η := η)
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).2])
  have hb' := (h.bounds (u := -2)
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).1])).2.1
  have hd : y 0 - y r ≤ 3 + x 0 ^ 2 := by
    change -2 - x 0 ^ 2 ≤ y r at hb'
    linarith [(abs_le.mp hy₀).2]
  have hm := mul_le_mul_of_nonneg_left hd hη₀
  exact abs_le.mpr ⟨by linarith [sq_nonneg (y 0)],by linarith⟩

/-- Unlike an earlier excursion, a small energy defect provides a
barrier even when no lower shooting height is known to exist. -/
theorem weak_arrival (hA : 0 < A) (hη : η ≤ 1)
    (hb : ∀ z ∈ Icc 0 A, |ε * F a b c z| ≤ η)
    (hsmall : η * (7 + 2 * A^2) ≤ A^2 / 2) :
    Arrives ε a b c A := by
  let M : ℝ := -2
  let B := ε * F a b c A
  let K := Icc 0 A ×ˢ Icc (M-A^2) B
  let g := fun y => (A^2 / 2 - y^2) / A
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have gc : Continuous g := by unfold g;fun_prop
  have g₀ : 0 < g 0 := by unfold g;rw [zero_pow (by decide : 2 ≠ 0),sub_zero]; positivity
  obtain ⟨d,hd,H⟩ := negative_speed (A := A) (B := B) (M := M-A^2) gc g₀ ε a b c
  apply finite_arrival (v := (A+B-(M-A^2))/d) hk hA
  intro x y s h hx
  have hy : y 0 = B := by rw [h.turn,hx]
  have hm (z) (hz : z ∈ Icc 0 (x 0)) : M + 1 ≤ ε * F a b c z := by
    rw [hx] at hz
    unfold M
    linarith [(abs_le.mp (hb z hz)).1]
  have hk' (p) (hp : p ∈ Icc 0 s) : (x p,y p) ∈ K := by
    have h' := (h.restrict hp).bounds hm
    rw [hx,hy] at h'
    exact h'
  have hg (p) (hp : p ∈ Icc 0 s) : g (y p) ≤ x p := by
    have he := (h.restrict hp).energy hη (by rw [hx];exact hb)
    rw [hx] at he
    have hx' : x p ≤ A := (h.le_peak hp).trans_eq hx
    apply (div_le_iff₀ hA).mpr
    nlinarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hx' (h.pos p hp).le]
  have he := hk' s (right_mem_Icc.mpr h.time)
  refine ⟨he,?_⟩
  have ht := h.deadline hd (show M-A^2 ≤ y s from he.2.1)
    (fun p hp => H _ (hk' _ hp) (hg _ hp) (h.velocity hp))
  rwa [hx,hy] at ht

theorem Excursion.energy_right (e : Excursion ε a b c t x y l r) (hη : η ≤ 1)
    (hb : ∀ z ∈ Icc 0 (x 0), |ε * F a b c z| ≤ η) (hs : s ∈ Icc 0 r) :
    |x s ^ 2 + y s ^ 2 - x 0 ^ 2| ≤ η * (7 + 2 * x 0 ^ 2) := by
  have hi (j) (hj : j ∈ Ico 0 r) :
      |x j ^ 2 + y j ^ 2 - x 0 ^ 2| ≤ η * (7 + 2 * x 0 ^ 2) := by
    have h : Run ε a b c x y j := ⟨hj.1,fun p hp => e.ode p
      ⟨e.left.le.trans hp.1,hp.2.trans hj.2.le⟩,fun p hp => e.positive p
      ⟨e.left.trans_le hp.1,hp.2.trans_lt hj.2⟩,e.turn⟩
    exact h.energy hη hb
  rcases hs.2.eq_or_lt with hsr | hsr
  · subst s
    have hr := e.ode r (right_mem_Icc.mpr (e.left.trans e.right).le)
    have hc : ContinuousAt (fun j => |x j ^ 2 + y j ^ 2 - x 0 ^ 2|) r :=
      (((hr.dx.continuousAt.pow 2).add (hr.dy.continuousAt.pow 2)).sub continuousAt_const).abs
    exact le_of_tendsto (hc.continuousWithinAt (s := Iio r)).tendsto
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT e.right)).mono
        fun j hj => hi j ⟨hj.1.le,hj.2⟩)
  · exact hi _ ⟨hs.1,hsr⟩

theorem Excursion.energy (e : Excursion ε a b c t x y l r) (hη : η ≤ 1)
    (hb : ∀ z ∈ Icc 0 (x 0), |ε * F a b c z| ≤ η) (hs : s ∈ Icc l r) :
    |x s ^ 2 + y s ^ 2 - x 0 ^ 2| ≤ η * (7 + 2 * x 0 ^ 2) := by
  rcases le_total 0 s with hp | hp
  · exact e.energy_right hη hb ⟨hp,hs.2⟩
  · have hn : ∀ z ∈ Icc 0 (x (-0)), |-ε * F a b c z| ≤ η := by
      simpa only [neg_zero,neg_mul,abs_neg] using hb
    simpa using e.reverse.energy_right hη hn
      (show -s ∈ Icc 0 (-l) from ⟨neg_nonneg.mpr hp,neg_le_neg hs.1⟩)

/-- Every fixed positive peak is realized for sufficiently small damping
of either sign. The full closed arc stays in any prescribed energy band. -/
theorem weak_arc (a b c : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), t ∈ heights ε a b c ∧
      ∀ {x y : ℝ → ℝ} {l r : ℝ}, Excursion ε a b c t x y l r →
      ∀ s ∈ Icc l r, |x s ^ 2 + y s ^ 2 - 2*t| < ρ := by
  let A := Real.sqrt (2*t)
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  have hA₂ : A^2 = 2*t := Real.sq_sqrt (mul_pos two_pos ht).le
  let D := 7 + 2*A^2
  let η := min 1 (min t (ρ/2) / D)
  have hD : 0 < D := by unfold D; positivity
  have hη : 0 < η := lt_min one_pos (div_pos (lt_min ht (half_pos hρ)) hD)
  have hη' : η ≤ 1 := min_le_left _ _
  have hsmall : η * D ≤ min t (ρ/2) := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hbound : η * (7 + 2*A^2) ≤ A^2 / 2 := by
    rw [show A^2/2 = t by linarith]
    exact hsmall.trans (min_le_left _ _)
  filter_upwards [small_force a b c A hη] with ε hb
  have hn : ∀ z ∈ Icc 0 A, |-ε * F a b c z| ≤ η := by
    simpa only [neg_mul,abs_neg] using hb
  refine ⟨?_,?_⟩
  · have hr := arrivals_height (weak_arrival hA hη' hb hbound)
      (weak_arrival hA hη' hn hbound)
    rwa [show A^2 / 2 = t by linarith] at hr
  · intro x y l r e s hs
    have hx : x 0 = A := by nlinarith [e.peak,e.positive _ ⟨e.left,e.right⟩]
    have he := e.energy hη' (by rw [hx];exact hb) hs
    rw [hx] at he
    rw [← hA₂]
    exact he.trans_lt ((hsmall.trans (min_le_right _ _)).trans_lt (half_lt_self hρ))

end
end Septic.Axis
end
