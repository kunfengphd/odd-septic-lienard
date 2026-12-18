module

public import SchwarzGlobal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Abstract equal-level pairing for Appendix D4. The change of variables
and the scalar comparison are the degree-independent arguments of
Pairing.lean. Here both level comparisons follow from the height
equations, without a polynomial formula for the profile. -/
open Set MeasureTheory
noncomputable section
namespace T35.SchwarzLow

variable {p q r : ℝ}

variable {φ k W : ℝ → ℝ}

/-- Substitute a strictly monotone profile, without assuming k is nonzero
at every interior point, or C is bounded at either end. -/
theorem substitute (hpq : p ≤ q) (hc : ContinuousOn φ (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt φ (k x) x)
    (hm : StrictMonoOn φ (Icc p q) ∨ StrictAntiOn φ (Icc p q))
    (hi : IntervalIntegrable (fun x => k x * W x) volume p q) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume (φ p) (φ q) ∧
      (∫ x in p..q, k x * W x) = (∫ v in φ p..φ q, G v) ∧
      ∀ x ∈ Icc p q, G (φ x) = W x := by
  let G := W ∘ Function.invFunOn φ (Icc p q)
  have hinj : InjOn φ (Icc p q) := hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have he (x : ℝ) (hx : x ∈ Icc p q) : G (φ x) = W x :=
    congrArg W (hinj.leftInvOn_invFunOn hx)
  have heq : EqOn (fun x => k x * W x) (fun x => (G ∘ φ) x * k x) (uIcc p q) := by
    rw [uIcc_of_le hpq]
    intro x hx
    simp only [Function.comp_apply, he x hx, mul_comm]
  have hi' := hi.congr_uIoo (heq.mono uIoo_subset_uIcc_self)
  have hcont : ContinuousOn φ (uIcc p q) := by rw [uIcc_of_le hpq]; exact hc
  have hder : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt φ (k x) x := by
    rw [min_eq_left hpq, max_eq_right hpq]
    exact hd
  rw [intervalIntegral.integral_congr heq]
  rcases hm with h | h
  · have hpos : ∀ x ∈ Ioo (min p q) (max p q), 0 ≤ k x := by
      rw [min_eq_left hpq, max_eq_right hpq]
      intro x hx
      rw [← (hd x hx).deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact h.monotoneOn.derivWithin_nonneg
    exact ⟨G, (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hcont hder hpos).mp hi', intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      hcont hder hpos, he⟩
  · have hneg : ∀ x ∈ Ioo (min p q) (max p q), k x ≤ 0 := by
      rw [min_eq_left hpq, max_eq_right hpq]
      intro x hx
      rw [← (hd x hx).deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact h.antitoneOn.derivWithin_nonpos
    exact ⟨G, (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
      hcont hder hneg).mp hi', intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      hcont hder hneg, he⟩

/-- A descent followed by an ascent through at least the same values has
positive weighted integral. The leftover ascent needs only nonnegativity.
No comparison is needed at the ends, where the weight may be singular. -/
theorem separated {s : ℝ} (hpq : p < q) (hqs : q ≤ s) (hsr : s < r)
    (hcommon : φ q = φ s) (he : φ p ≤ φ r)
    (hc : ContinuousOn φ (Icc p r))
    (hd : ∀ x ∈ Ioo p r, HasDerivAt φ (k x) x)
    (hleft : StrictAntiOn φ (Icc p q)) (hright : StrictMonoOn φ (Icc s r))
    (hi : IntervalIntegrable (fun x => k x * W x) volume p r)
    (hpair : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo s r, φ x = φ y → W x < W y)
    (hrest : ∀ y ∈ Ioo s r, φ p < φ y → 0 ≤ W y) :
    0 < (∫ x in p..q, k x * W x) + ∫ x in s..r, k x * W x := by
  have hqr := hqs.trans_lt hsr
  have hps := hpq.trans_le hqs
  have hpr := hpq.trans hqr
  have hl := hc.mono (Icc_subset_Icc le_rfl hqr.le)
  have hr := hc.mono (Icc_subset_Icc hps.le le_rfl)
  have hiL : IntervalIntegrable (fun x => k x * W x) volume p q := by
    apply hi.mono_set
    rw [uIcc_of_le hpq.le, uIcc_of_le hpr.le]
    exact Icc_subset_Icc le_rfl hqr.le
  have hiR : IntervalIntegrable (fun x => k x * W x) volume s r := by
    apply hi.mono_set
    rw [uIcc_of_le hsr.le, uIcc_of_le hpr.le]
    exact Icc_subset_Icc hps.le le_rfl
  obtain ⟨L,hLi,hL,hLe⟩ := substitute hpq.le hl
    (fun x hx => hd x ⟨hx.1,hx.2.trans hqr⟩) (Or.inr hleft) hiL
  obtain ⟨R,hRi,hR,hRe⟩ := substitute hsr.le hr
    (fun x hx => hd x ⟨hps.trans hx.1,hx.2⟩) (Or.inl hright) hiR
  rw [← hcommon] at hRi hR
  have hq := hleft (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq
  have hqr' := hq.le.trans he
  have hiM : IntervalIntegrable R volume (φ q) (φ p) := by
    apply hRi.mono_set
    rw [uIcc_of_le hq.le, uIcc_of_le hqr']
    exact Icc_subset_Icc le_rfl he
  have hiT : IntervalIntegrable R volume (φ p) (φ r) := by
    apply hRi.mono_set
    rw [uIcc_of_le he, uIcc_of_le hqr']
    exact Icc_subset_Icc hq.le le_rfl
  have hstrict : (∫ v in φ q..φ p, L v) < ∫ v in φ q..φ p, R v := by
    rw [← sub_pos, ← intervalIntegral.integral_sub hiM hLi.symm]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hiM.sub hLi.symm) _ hq
    intro v hv
    obtain ⟨x,hx,hxv⟩ := intermediate_value_Ioo' hpq.le hl hv
    obtain ⟨y,hy,hyv⟩ := intermediate_value_Ioo hsr.le hr
      (show v ∈ Ioo (φ s) (φ r) from ⟨hcommon ▸ hv.1,hv.2.trans_le he⟩)
    have hvL := hLe x (Ioo_subset_Icc_self hx)
    have hvR := hRe y (Ioo_subset_Icc_self hy)
    rw [hxv] at hvL
    rw [hyv] at hvR
    rw [hvL, hvR]
    exact sub_pos.mpr (hpair x hx y hy (hxv.trans hyv.symm))
  have htail : 0 ≤ ∫ v in φ p..φ r, R v := by
    have hz : IntervalIntegrable (fun _ => (0 : ℝ)) volume (φ p) (φ r) := intervalIntegrable_const
    rw [← intervalIntegral.integral_zero (a := φ p) (b := φ r) (μ := volume)]
    apply intervalIntegral.integral_mono_on_of_le_Ioo he hz hiT
    intro v hv
    obtain ⟨y,hy,hyv⟩ := intermediate_value_Ioo hsr.le hr
      (show v ∈ Ioo (φ s) (φ r) from ⟨hcommon ▸ hq.trans hv.1,hv.2⟩)
    rw [← hyv, hRe y (Ioo_subset_Icc_self hy)]
    exact hrest y hy (hyv.symm ▸ hv.1)
  rw [hL, hR,
    intervalIntegral.integral_symm (φ q) (φ p),
    ← intervalIntegral.integral_add_adjacent_intervals hiM hiT]
  linarith only [hstrict, htail]

/-- A descent followed by an ascent through at least the same values has
positive weighted integral. The leftover ascent needs only nonnegativity.
No comparison is needed at the ends, where the weight may be singular. -/
theorem down_up (hpq : p < q) (hqr : q < r) (he : φ p ≤ φ r)
    (hc : ContinuousOn φ (Icc p r))
    (hd : ∀ x ∈ Ioo p r, HasDerivAt φ (k x) x)
    (hleft : StrictAntiOn φ (Icc p q)) (hright : StrictMonoOn φ (Icc q r))
    (hi : IntervalIntegrable (fun x => k x * W x) volume p r)
    (hpair : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo q r, φ x = φ y → W x < W y)
    (hrest : ∀ y ∈ Ioo q r, φ p < φ y → 0 ≤ W y) :
    0 < ∫ x in p..r, k x * W x := by
  have hpr := hpq.trans hqr
  have hiL : IntervalIntegrable (fun x => k x * W x) volume p q := by
    apply hi.mono_set
    rw [uIcc_of_le hpq.le, uIcc_of_le hpr.le]
    exact Icc_subset_Icc le_rfl hqr.le
  have hiR : IntervalIntegrable (fun x => k x * W x) volume q r := by
    apply hi.mono_set
    rw [uIcc_of_le hqr.le, uIcc_of_le hpr.le]
    exact Icc_subset_Icc hpq.le le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  exact separated hpq le_rfl hqr rfl he hc hd hleft hright hi hpair hrest

/-- A single summand of C increases for every natural exponent, including zero. -/
theorem summand_lt (j : ℕ) {a₁ a₂ u₁ u₂ : ℝ}
    (ha : a₂ < a₁) (hp : 0 < a₂) (hu : 0 < u₁) (hw : u₁ ≤ u₂) :
    u₁ ^ j / a₁ ^ (j+1) < u₂ ^ j / a₂ ^ (j+1) := by
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_left (pow_pos hu j) (pow_pos hp (j+1))
      (pow_lt_pow_left₀ ha hp.le (Nat.succ_ne_zero j)))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le hw j) (pow_pos hp (j+1)).le)


variable {A B U V : ℝ → ℝ}

/-- Continuous data of the compact part of one branch. The plus side
uses φ, and the minus side uses -φ. -/
structure Side (p r : ℝ) (φ A U : ℝ → ℝ) : Prop where
  ca : ContinuousOn A (Icc p r)
  cu : ContinuousOn U (Icc p r)
  ap : ∀ x ∈ Icc p r, 0 < A x
  up : ∀ x ∈ Icc p r, 0 < U x
  da : ∀ x ∈ Ioo p r, HasDerivAt (A + φ) (-1 / A x) x
  du : ∀ x ∈ Ioo p r, HasDerivAt U (U x / A x ^ 2) x

theorem Side.increase (S : Side p r φ A U) (hc : ContinuousOn φ (Icc p r))
    {x y : ℝ} (hx : x ∈ Icc p r) (hy : y ∈ Icc p r) (hxy : x < y)
    (he : φ x = φ y) (j : ℕ) :
    U x ^ j / A x ^ (j+1) < U y ^ j / A y ^ (j+1) := by
  have ma : StrictAntiOn (A + φ) (Icc p r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (S.ca.add hc)
    rw [interior_Icc]
    intro z hz
    rw [(S.da z hz).deriv]
    exact div_neg_of_neg_of_pos neg_one_lt_zero (S.ap z (Ioo_subset_Icc_self hz))
  have mu : StrictMonoOn U (Icc p r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) S.cu
    rw [interior_Icc]
    intro z hz
    rw [(S.du z hz).deriv]
    exact div_pos (S.up z (Ioo_subset_Icc_self hz)) (pow_pos (S.ap z (Ioo_subset_Icc_self hz)) _)
  have ha := ma hx hy hxy
  rw [Pi.add_apply, Pi.add_apply, he] at ha
  exact summand_lt j (lt_of_add_lt_add_right ha) (S.ap y hy) (S.up x hx) (mu hx hy hxy).le

def weight (A B U V : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  U x ^ j / A x ^ (j+1) + V x ^ j / B x ^ (j+1)

/-- A single pair of branches yields the strict signs for all exponents. -/
theorem positive (L : Side p r φ A U) (R : Side p r (-φ) B V)
    (hpq : p < q) (hqr : q < r) (he : φ p ≤ φ r)
    (hc : ContinuousOn φ (Icc p r)) (hd : ∀ x ∈ Ioo p r, HasDerivAt φ (k x) x)
    (hl : StrictAntiOn φ (Icc p q)) (hr : StrictMonoOn φ (Icc q r))
    (hi : IntervalIntegrable k volume p r) (j : ℕ) :
    0 < ∫ x in p..r, k x * weight A B U V j x := by
  have cw : ContinuousOn (weight A B U V j) (uIcc p r) := by
    rw [uIcc_of_le (hpq.trans hqr).le]
    exact ((L.cu.pow j).div (L.ca.pow (j+1)) (fun x hx => (pow_pos (L.ap x hx) _).ne')).add
      ((R.cu.pow j).div (R.ca.pow (j+1)) (fun x hx => (pow_pos (R.ap x hx) _).ne'))
  apply down_up hpq hqr he hc hd hl hr (hi.mul_continuousOn cw)
  · intro x hx y hy h
    have hx' : x ∈ Icc p r := ⟨hx.1.le, (hx.2.trans hqr).le⟩
    have hy' : y ∈ Icc p r := ⟨(hpq.trans hy.1).le, hy.2.le⟩
    have hxy := hx.2.trans hy.1
    exact add_lt_add (L.increase hc hx' hy' hxy h j)
      (R.increase hc.neg hx' hy' hxy (congrArg Neg.neg h) j)
  · intro y hy _
    have h : y ∈ Icc p r := ⟨(hpq.trans hy.1).le, hy.2.le⟩
    exact add_nonneg (div_pos (pow_pos (L.up y h) _) (pow_pos (L.ap y h) _)).le
      (div_pos (pow_pos (R.up y h) _) (pow_pos (R.ap y h) _)).le

/-- At zero the possible singularity of k is covered by the continuous
primitive √(2x), including when the given numerator is nonzero at zero. -/
theorem integrable_k {F : ℝ → ℝ} {ε : ℝ} (hr : 0 ≤ r) (hf : Continuous F) :
    IntervalIntegrable (Shape.k ε F) volume 0 r := by
  have hi : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (2*x)) volume 0 r := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun x : ℝ => Real.sqrt (2*x)) (by fun_prop) ?_ ?_
    · rw [min_eq_left hr, max_eq_right hr]
      exact fun _ hx => Shape.sqrt_twice hx.1
    · exact fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h : ContinuousOn (fun x => ε * F (2*x)) (uIcc 0 r) := by fun_prop
  unfold Shape.k
  simpa only [← mul_div_assoc, mul_one] using hi.continuousOn_mul h

open SchwarzIntegral SchwarzGlobal

/-- Supply a transported section with its two low integrals directly.
Neither sign on the low integrals is an input. -/
def sectionOfPairing {t D₁ Z₀ : ℝ} {P Q W X l l' : ℝ → ℝ}
    (L : Side p r φ A U) (R : Side p r (-φ) B V)
    (hpq : p < q) (hqr : q < r) (he : φ p ≤ φ r)
    (hc : ContinuousOn φ (Icc p r)) (hd : ∀ x ∈ Ioo p r, HasDerivAt φ (k x) x)
    (hl : StrictAntiOn φ (Icc p q)) (hr : StrictMonoOn φ (Icc q r))
    (hi : IntervalIntegrable k volume p r)
    (arc : Pair r t (-k) P Q W X)
    (ds : D₁ = (∫ x in r..t, l x * (W x + X x)) -
      ∫ x in p..r, k x * weight A B U V 1 x)
    (zs : Z₀ = 3 * (∫ x in p..r, k x * weight A B U V 2 x) +
      l r * density P Q W X r + ∫ x in r..t, l' x * density P Q W X x) :
    Section r t k l l' D₁ Z₀ :=
  ⟨P, Q, W, X, arc, _, _, positive L R hpq hqr he hc hd hl hr hi 1,
    positive L R hpq hqr he hc hd hl hr hi 2, ds, zs⟩

end T35.SchwarzLow

#print axioms T35.SchwarzLow.positive
#print axioms T35.SchwarzLow.integrable_k
#print axioms T35.SchwarzLow.sectionOfPairing
