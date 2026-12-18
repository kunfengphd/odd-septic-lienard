import MMoment

/-! Raw fold gradients. The peak and the axis imply strict positivity for
both families of quadratic forms without any assumption on a density. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MMoment

def raw (a b : ℝ) (w Z : ℝ → ℝ) (j : ℕ) :=
  (∫ s in a..b, w s * Z s ^ j) / (∫ s in a..b, w s)

structure FullArc (a b T : ℝ) (w Z : ℝ → ℝ) : Prop extends ArcData a b T w Z where
  left_zero : Z a = 0
  has_peak : ∃ p ∈ Ioo a b, Z p = T

variable {a b T : ℝ} {w Z : ℝ → ℝ} {q : ℕ} {u : Vec q}

theorem FullArc.top_pos (h : FullArc a b T w Z) : 0 < T := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr h.span
  exact (h.zpos s hs).1.trans_le (h.zpos s hs).2

theorem FullArc.surj (h : FullArc a b T w Z) {z : ℝ} (hz : z ∈ Ioo 0 T) :
    ∃ s ∈ Ioo a b, Z s = z := by
  obtain ⟨p,hp,he⟩ := h.has_peak
  have hc : ContinuousOn Z (Icc a p) :=
    h.argument.mono (Icc_subset_Icc le_rfl hp.2.le)
  have hz' : z ∈ Icc (Z a) (Z p) := by
    rw [h.left_zero,he]
    exact Ioo_subset_Icc_self hz
  obtain ⟨s,hs,hsz⟩ := intermediate_value_Icc hp.1.le hc hz'
  refine ⟨s,⟨hs.1.lt_of_ne ?_,lt_of_le_of_lt hs.2 hp.2⟩,hsz⟩
  intro heq
  subst s
  exact hz.1.ne (h.left_zero.symm.trans hsz)

theorem FullArc.test (h : FullArc a b T w Z) (hu : u ≠ 0) (r : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ z ∈ Ioc 0 T, 0 ≤ g z)
    (hp : ∀ z ∈ Ioo 0 T, 0 < g z) :
    0 < (∫ s in a..b, w s * Z s ^ r * value u (Z s) ^ 2 * g (Z s)) := by
  have hc : ContinuousOn (fun s => value u (Z s)) (Icc a b) := by
    unfold value
    exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (h.argument.pow _)
  refine integral_positive h.span
    (((h.weight.mul (h.argument.pow _)).mul (hc.pow _)).mul
      (hg.comp_continuousOn h.argument)) ?_ ?_
  · intro s hs
    exact mul_nonneg (mul_nonneg (mul_nonneg (h.wpos s hs).le
      (pow_nonneg (h.zpos s hs).1.le _)) (sq_nonneg _)) (hn _ (h.zpos s hs))
  obtain ⟨v,hv,hval⟩ := value_some hu h.top_pos
  have hz : T*v^2 ∈ Ioo 0 T :=
    ⟨mul_pos h.top_pos (pow_pos hv.1 _),
      mul_lt_of_lt_one_right h.top_pos (by nlinarith [hv.1,hv.2])⟩
  obtain ⟨s,hs,he⟩ := h.surj hz
  refine ⟨s,hs,?_⟩
  rw [he]
  exact mul_pos (mul_pos (mul_pos (h.wpos s hs) (pow_pos hz.1 _))
    (sq_pos_of_ne_zero hval)) (hp _ hz)

theorem FullArc.form_raw (h : FullArc a b T w Z) (r : ℕ) (u : Vec q) :
    form (raw a b w Z) r u =
      (∫ s in a..b, w s * Z s ^ r * value u (Z s) ^ 2) / (∫ s in a..b, w s) := by
  let A := ∫ s in a..b, w s
  have hc (j : ℕ) : ContinuousOn (fun s => w s * Z s ^ j) (Icc a b) :=
    h.weight.mul (h.argument.pow _)
  have he : raw a b w Z = fun j => A⁻¹ * (∫ s in a..b, w s * Z s ^ j) := by
    funext j
    rw [raw,div_eq_inv_mul]
  rw [he,form_scale,form_integral h.span hc]
  simp_rw [form_power]
  exact (div_eq_inv_mul _ _).symm

theorem FullArc.positive_raw (h : FullArc a b T w Z) : Positive T (raw a b w Z) := by
  constructor
  · simp [raw,h.mass.ne']
  · intro r q u hu
    rw [h.form_raw]
    apply div_pos _ h.mass
    simpa only [mul_one] using h.test hu r (g := fun _ => 1) continuous_const
      (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one)
  intro r q u hu
  have hv := h.test hu r (g := fun z => T-z) (by fun_prop)
    (fun z hz => sub_nonneg.mpr hz.2) (fun z hz => sub_pos.mpr hz.2)
  have hc (k : ℕ) : ContinuousOn (fun s => w s * Z s ^ k * value u (Z s) ^ 2)
      (Icc a b) := by
    refine (h.weight.mul (h.argument.pow _)).mul (ContinuousOn.pow ?_ _)
    unfold value
    exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (h.argument.pow _)
  rw [form_slack,h.form_raw,h.form_raw,← mul_div_assoc,← sub_div]
  apply div_pos _ h.mass
  have hT : ContinuousOn (fun s => T * (w s * Z s ^ r * value u (Z s) ^ 2))
      (Icc a b) := continuousOn_const.mul (hc r)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (hT.intervalIntegrable_of_Icc h.span.le)
    ((hc (r+1)).intervalIntegrable_of_Icc h.span.le)]
  have eq (s : ℝ) : T * (w s * Z s ^ r * value u (Z s) ^ 2) -
      w s * Z s ^ (r+1) * value u (Z s) ^ 2 =
      w s * Z s ^ r * value u (Z s) ^ 2 * (T - Z s) := by ring
  simp_rw [eq]
  exact hv

/-- Every interval adjoining the top carries positive mass. Integrating
the continuous positive part avoids introducing a measure restriction. -/
theorem FullArc.lower (h : FullArc a b T w Z) {y : ℝ} (hy : 0 < y) (hyT : y < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c*y^n ≤ raw a b w Z n := by
  let A := ∫ s in a..b, w s
  let g (s : ℝ) := w s * (max (Z s - y) 0 / T)
  have hT := h.top_pos
  have ha : 0 < A := h.mass
  have hc' : Continuous (fun z : ℝ => max (z-y) 0 / T) := by fun_prop
  have hg : ContinuousOn g (Icc a b) :=
    h.weight.mul (hc'.comp_continuousOn h.argument)
  have hm : 0 < ∫ s in a..b, g s := by
    apply integral_positive h.span hg
    · intro s hs
      exact mul_nonneg (h.wpos _ hs).le (div_nonneg (le_max_right _ _) hT.le)
    obtain ⟨p,hp,he⟩ := h.has_peak
    refine ⟨p,hp,mul_pos (h.wpos _ hp) (div_pos ?_ hT)⟩
    rw [he]
    exact lt_max_of_lt_left (sub_pos.mpr hyT)
  refine ⟨(∫ s in a..b, g s)/A,div_pos hm ha,fun n => ?_⟩
  rw [raw,div_mul_eq_mul_div,← intervalIntegral.integral_mul_const]
  apply div_le_div_of_nonneg_right _ ha.le
  have hc : ContinuousOn (fun s => w s * Z s ^ n) (Icc a b) := h.weight.mul (h.argument.pow n)
  have hl : ContinuousOn (fun s => g s * y ^ n) (Icc a b) := hg.mul continuousOn_const
  apply le_of_lt
  rw [← sub_pos,← intervalIntegral.integral_sub
    (hc.intervalIntegrable_of_Icc h.span.le)
    (hl.intervalIntegrable_of_Icc h.span.le)]
  have hs (s : ℝ) (hs : s ∈ Ioo a b) : g s * y ^ n < w s * Z s ^ n := by
    have hx := h.zpos s hs
    unfold g
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (h.wpos s hs)
    by_cases he : Z s ≤ y
    · rw [max_eq_right (sub_nonpos.mpr he),zero_div,zero_mul]
      exact pow_pos hx.1 n
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge he))]
    have ht : (Z s - y)/T < 1 := (div_lt_one hT).mpr (by linarith [hx.2])
    exact (mul_lt_of_lt_one_left (pow_pos hy n) ht).trans_le
      (pow_le_pow_left₀ hy.le (le_of_not_ge he) n)
  obtain ⟨s,hs'⟩ := nonempty_Ioo.mpr h.span
  exact integral_positive h.span (hc.sub hl) (fun i hi => (sub_pos.mpr (hs i hi)).le)
    ⟨s,hs',sub_pos.mpr (hs s hs')⟩

end Rotor.MMoment
