module

public import Physical
public import Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Equal-profile comparison and paired integrals

All heights belong to a single peak. Interior level comparisons do not
require endpoint regularity. For the integral argument the product of the
weight with the profile derivative is assumed interval integrable, which
allows singularities at the base or peak.
-/

@[expose] public section
open Set MeasureTheory

namespace Septic.Pairing
noncomputable section

variable {ε a b c l r z p q t x y : ℝ} {u : ℝ → ℝ}
  {A B U V : ℝ → ℝ → ℝ}

def C (j : ℕ) (A B U V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  U x t ^ j / A x t ^ (j+1) + V x t ^ j / B x t ^ (j+1)

/-- Strict contraction of both distances follows from the two inverse
identities and equality of the profiles. The first level may be zero. -/
theorem contract (H : Physical.Peak ε a b c u l r z)
    (hxy : x < y) (he : Physical.phi ε a b c x = Physical.phi ε a b c y)
    {a₁ b₁ a₂ b₂ : ℝ}
    (hap : Physical.phi ε a b c x + a₁ ∈ Icc z r)
    (haq : Physical.phi ε a b c y + a₂ ∈ Icc z r)
    (hbp : Physical.phi ε a b c x - b₁ ∈ Icc l z)
    (hbq : Physical.phi ε a b c y - b₂ ∈ Icc l z)
    (hax : u (Physical.phi ε a b c x + a₁) = x)
    (hay : u (Physical.phi ε a b c y + a₂) = y)
    (hbx : u (Physical.phi ε a b c x - b₁) = x)
    (hby : u (Physical.phi ε a b c y - b₂) = y) :
    a₂ < a₁ ∧ b₂ < b₁ := by
  have ha : Physical.phi ε a b c y + a₂ < Physical.phi ε a b c x + a₁ := by
    apply lt_of_not_ge
    intro h
    have h₀ := H.decreasing.antitoneOn hap haq h
    rw [hax, hay] at h₀
    exact hxy.not_ge h₀
  have hb := (H.increasing.lt_iff_lt hbp hbq).mp (by rw [hbx, hby]; exact hxy)
  rw [he] at ha hb
  exact ⟨by linarith only [ha], by linarith only [hb]⟩

/-- A single summand of C increases for every natural exponent, including zero. -/
theorem summand_lt (j : ℕ) {a₁ a₂ u₁ u₂ : ℝ}
    (ha : a₂ < a₁) (hp : 0 < a₂) (hu : 0 < u₁) (hw : u₁ ≤ u₂) :
    u₁ ^ j / a₁ ^ (j+1) < u₂ ^ j / a₂ ^ (j+1) := by
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_left (pow_pos hu j) (pow_pos hp (j+1))
      (pow_lt_pow_left₀ ha hp.le (Nat.succ_ne_zero j)))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le hw j) (pow_pos hp (j+1)).le)

/-- Increasing velocities on a closed segment require the height equation
only on its interior. -/
theorem velocity_lt (hxy : x < y) (hc : ContinuousOn (fun s => U s t) (Icc x y))
    (hp : ∀ s ∈ Ioo x y, 0 < A s t ∧ 0 < U s t)
    (hd : ∀ s ∈ Ioo x y, HasDerivAt (fun h => U h t) (U s t / A s t ^ 2) s) :
    U x t < U y t := by
  have hmono : StrictMonoOn (fun s => U s t) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    exact div_pos (hp s hs).2 (pow_pos (hp s hs).1 2)
  exact hmono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

/-- A fixed section of the two inverse branches at the same peak.
The positivity statements for the distances follow from transversality. -/
structure SectionAt (ε a b c : ℝ) (u : ℝ → ℝ) (l r z : ℝ)
    (A B : ℝ → ℝ → ℝ) (t x : ℝ) : Prop where
  upper : Physical.phi ε a b c x + A x t ∈ Icc z r
  lower : Physical.phi ε a b c x - B x t ∈ Icc l z
  upperEq : u (Physical.phi ε a b c x + A x t) = x
  lowerEq : u (Physical.phi ε a b c x - B x t) = x
  ap : 0 < A x t
  bp : 0 < B x t

/-- For a strictly interior level the two inverse identities imply
transversality, by the signs on the sides of the peak. -/
theorem section_of_hits (H : Physical.Peak ε a b c u l r z)
    (ha : Physical.phi ε a b c x + A x t ∈ Ioo z r)
    (hb : Physical.phi ε a b c x - B x t ∈ Ioo l z)
    (he : u (Physical.phi ε a b c x + A x t) = x)
    (hf : u (Physical.phi ε a b c x - B x t) = x) :
    SectionAt ε a b c u l r z A B t x := by
  have h₁ := (H.upperSign _ ha).2
  have h₂ := (H.lowerSign _ hb).2
  rw [he] at h₁
  rw [hf] at h₂
  exact ⟨Ioo_subset_Icc_self ha, Ioo_subset_Icc_self hb, he, hf,
    by linarith only [h₁], by linarith only [h₂]⟩

/-- Equal-level comparison for C₀, C₁, C₂ and all higher integer powers.
Only the first two velocity equations in height are used. -/
theorem compare_of_variation (j : ℕ) (H : Physical.Peak ε a b c u l r z)
    (hxy : x < y) (he : Physical.phi ε a b c x = Physical.phi ε a b c y)
    (hs : ∀ s ∈ Icc x y, SectionAt ε a b c u l r z A B t s)
    (hv : ∀ s ∈ Icc x y, 0 < U s t ∧ 0 < V s t)
    (huC : ContinuousOn (fun s => U s t) (Icc x y))
    (hvC : ContinuousOn (fun s => V s t) (Icc x y))
    (hd : ∀ s ∈ Ioo x y, HasDerivAt (fun v => U v t) (U s t / A s t ^ 2) s ∧
      HasDerivAt (fun v => V v t) (V s t / B s t ^ 2) s) :
    C j A B U V t x < C j A B U V t y := by
  have hx := hs x (left_mem_Icc.mpr hxy.le)
  have hy := hs y (right_mem_Icc.mpr hxy.le)
  obtain ⟨ha,hb⟩ := contract H hxy he hx.upper hy.upper hx.lower hy.lower
    hx.upperEq hy.upperEq hx.lowerEq hy.lowerEq
  have hu := velocity_lt (A := A) hxy huC (fun s h =>
    ⟨(hs s (Ioo_subset_Icc_self h)).ap, (hv s (Ioo_subset_Icc_self h)).1⟩)
    (fun s h => (hd s h).1)
  have hw := velocity_lt (A := B) hxy hvC (fun s h =>
    ⟨(hs s (Ioo_subset_Icc_self h)).bp, (hv s (Ioo_subset_Icc_self h)).2⟩)
    (fun s h => (hd s h).2)
  have h₀ := hv x (left_mem_Icc.mpr hxy.le)
  exact add_lt_add (summand_lt j ha hy.ap h₀.1 hu.le) (summand_lt j hb hy.bp h₀.2 hw.le)

/-- Equal-level comparison for C₀, C₁, C₂ and all higher integer powers.
The two height equations are obtained from the local inverse laws. -/
theorem compare (j : ℕ) (H : Physical.Peak ε a b c u l r z)
    (hxy : x < y) (he : Physical.phi ε a b c x = Physical.phi ε a b c y)
    (hs : ∀ s ∈ Icc x y, SectionAt ε a b c u l r z A B t s)
    (hv : ∀ s ∈ Icc x y, 0 < U s t ∧ 0 < V s t)
    (huC : ContinuousOn (fun s => U s t) (Icc x y))
    (hvC : ContinuousOn (fun s => V s t) (Icc x y))
    (hd : ∀ s ∈ Ioo x y, ∃ k ξ η, Inverse.Laws A U s t k ξ ∧ Inverse.Laws B V s t (-k) η) :
    C j A B U V t x < C j A B U V t y := by
  apply compare_of_variation j H hxy he hs hv huC hvC
  intro s h
  obtain ⟨_,_,_,h₁,h₂⟩ := hd s h
  exact ⟨h₁.variation,h₂.variation⟩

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

/-- The reversed comparison by negating the profile. -/
theorem up_down (hpq : p < q) (hqr : q < r) (he : φ r ≤ φ p)
    (hc : ContinuousOn φ (Icc p r))
    (hd : ∀ x ∈ Ioo p r, HasDerivAt φ (k x) x)
    (hleft : StrictMonoOn φ (Icc p q)) (hright : StrictAntiOn φ (Icc q r))
    (hi : IntervalIntegrable (fun x => k x * W x) volume p r)
    (hpair : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo q r, φ x = φ y → W x < W y)
    (hrest : ∀ y ∈ Ioo q r, φ y < φ p → 0 ≤ W y) :
    (∫ x in p..r, k x * W x) < 0 := by
  have hi' : IntervalIntegrable (fun x => -k x * W x) volume p r := by
    simp_rw [neg_mul]
    exact hi.neg
  have h := down_up (φ := fun x => -φ x) (k := fun x => -k x) hpq hqr
    (neg_le_neg he) hc.neg (fun x hx => (hd x hx).neg)
    (fun _ hx _ hy hxy => neg_lt_neg (hleft hx hy hxy))
    (fun _ hx _ hy hxy => neg_lt_neg (hright hx hy hxy)) hi'
    (fun x hx y hy heq => hpair x hx y hy (neg_injective heq))
    (fun y hy hlt => hrest y hy (neg_lt_neg_iff.mp hlt))
  simpa only [neg_mul, intervalIntegral.integral_neg, neg_pos] using h

/-- For C₀ all peak velocities drop out. No variation equation or
positivity of U and V is needed. -/
theorem compare_zero (H : Physical.Peak ε a b c u l r z)
    (hxy : x < y) (he : Physical.phi ε a b c x = Physical.phi ε a b c y)
    (hx : SectionAt ε a b c u l r z A B t x)
    (hy : SectionAt ε a b c u l r z A B t y) :
    C 0 A B U V t x < C 0 A B U V t y := by
  obtain ⟨ha,hb⟩ := contract H hxy he hx.upper hy.upper hx.lower hy.lower
    hx.upperEq hy.upperEq hx.lowerEq hy.lowerEq
  simp only [C, pow_zero, zero_add, pow_one]
  exact add_lt_add (div_lt_div_of_pos_left one_pos hy.ap ha)
    (div_lt_div_of_pos_left one_pos hy.bp hb)

/-- A compact statement of the open-interval data needed for C_j.
In particular neither the base nor the peak requires a prescribed value. -/
structure Segment (j : ℕ) (ε a b c : ℝ) (u : ℝ → ℝ) (l r z : ℝ)
    (A B U V : ℝ → ℝ → ℝ) (t p q : ℝ) : Prop where
  peak : Physical.Peak ε a b c u l r z
  sections : ∀ x ∈ Ioo p q, SectionAt ε a b c u l r z A B t x
  velocity : j ≠ 0 → ∀ x ∈ Ioo p q, 0 < U x t ∧ 0 < V x t ∧
    HasDerivAt (fun v => U v t) (U x t / A x t ^ 2) x ∧
    HasDerivAt (fun v => V v t) (V x t / B x t ^ 2) x

variable {j : ℕ} {d : ℝ}

theorem Segment.positive (S : Segment j ε a b c u l r z A B U V t p d)
    (hx : x ∈ Ioo p d) : 0 < C j A B U V t x := by
  have hs := S.sections x hx
  have hv : 0 < U x t ^ j ∧ 0 < V x t ^ j := by
    by_cases h : j = 0
    · simp [h]
    · have hh := S.velocity h x hx
      exact ⟨pow_pos hh.1 _, pow_pos hh.2.1 _⟩
  exact add_pos (div_pos hv.1 (pow_pos hs.ap _)) (div_pos hv.2 (pow_pos hs.bp _))

theorem Segment.ordered (S : Segment j ε a b c u l r z A B U V t p d)
    (hx : x ∈ Ioo p d) (hy : y ∈ Ioo p d) (hxy : x < y)
    (he : Physical.phi ε a b c x = Physical.phi ε a b c y) :
    C j A B U V t x < C j A B U V t y := by
  by_cases hj : j = 0
  · rw [hj]
    exact compare_zero S.peak hxy he (S.sections x hx) (S.sections y hy)
  have sub : Icc x y ⊆ Ioo p d := fun _ hv => ⟨hx.1.trans_le hv.1, hv.2.trans_lt hy.2⟩
  have hvel := S.velocity hj
  exact compare_of_variation j S.peak hxy he (fun v hv => S.sections v (sub hv))
    (fun v hv => ⟨(hvel v (sub hv)).1,(hvel v (sub hv)).2.1⟩)
    (fun v hv => (hvel v (sub hv)).2.2.1.continuousAt.continuousWithinAt)
    (fun v hv => (hvel v (sub hv)).2.2.2.continuousAt.continuousWithinAt)
    (fun v hv => (hvel v (sub (Ioo_subset_Icc_self hv))).2.2)

/-- Positive integral in the main sign case, with p = ℓ, q = d₁ and endpoint d. -/
theorem Segment.down_up (S : Segment j ε a b c u l r z A B U V t p d)
    (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d)
    (he : Physical.phi ε a b c p ≤ Physical.phi ε a b c d)
    (hleft : StrictAntiOn (Physical.phi ε a b c) (Icc p q))
    (hright : StrictMonoOn (Physical.phi ε a b c) (Icc q d))
    (hi : IntervalIntegrable (fun x => Physical.k ε a b c x * C j A B U V t x) volume p d) :
    0 < ∫ x in p..d, Physical.k ε a b c x * C j A B U V t x := by
  have hc : Continuous (Physical.phi ε a b c) := by
    unfold Physical.phi Physical.F
    fun_prop
  exact Pairing.down_up hpq hqd he hc.continuousOn
    (fun _ hx => Physical.phi_derivative (hp.trans_lt hx.1)) hleft hright hi
    (fun _ hx _ hy heq => S.ordered ⟨hx.1,hx.2.trans hqd⟩ ⟨hpq.trans hy.1,hy.2⟩
      (hx.2.trans hy.1) heq)
    (fun _ hy _ => (S.positive ⟨hpq.trans hy.1,hy.2⟩).le)

/-- Negative integral for the opposite pair of turns. -/
theorem Segment.up_down (S : Segment j ε a b c u l r z A B U V t p d)
    (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d)
    (he : Physical.phi ε a b c d ≤ Physical.phi ε a b c p)
    (hleft : StrictMonoOn (Physical.phi ε a b c) (Icc p q))
    (hright : StrictAntiOn (Physical.phi ε a b c) (Icc q d))
    (hi : IntervalIntegrable (fun x => Physical.k ε a b c x * C j A B U V t x) volume p d) :
    (∫ x in p..d, Physical.k ε a b c x * C j A B U V t x) < 0 := by
  have hc : Continuous (Physical.phi ε a b c) := by
    unfold Physical.phi Physical.F
    fun_prop
  exact Pairing.up_down hpq hqd he hc.continuousOn
    (fun _ hx => Physical.phi_derivative (hp.trans_lt hx.1)) hleft hright hi
    (fun _ hx _ hy heq => S.ordered ⟨hx.1,hx.2.trans hqd⟩ ⟨hpq.trans hy.1,hy.2⟩
      (hx.2.trans hy.1) heq)
    (fun _ hy _ => (S.positive ⟨hpq.trans hy.1,hy.2⟩).le)

/-- The remaining three-turn pairing when the middle maximum is at or
below the initial profile value. If strictly below, cut the first descent
and last ascent at that maximum and pair the two outer portions. -/
theorem two_pairs {s : ℝ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hmid : φ r ≤ φ p) (hend : φ p ≤ φ t)
    (hc : ContinuousOn φ (Icc p t))
    (hd : ∀ x ∈ Ioo p t, HasDerivAt φ (k x) x)
    (h₁ : StrictAntiOn φ (Icc p q)) (h₂ : StrictMonoOn φ (Icc q r))
    (h₃ : StrictAntiOn φ (Icc r s)) (h₄ : StrictMonoOn φ (Icc s t))
    (hi : IntervalIntegrable (fun x => k x * W x) volume p t)
    (hpair : ∀ x ∈ Ioo p t, ∀ y ∈ Ioo p t, x < y → φ x = φ y → W x < W y)
    (hpos : ∀ x ∈ Ioo p t, 0 ≤ W x) :
    0 < ∫ x in p..t, k x * W x := by
  have hpr := hpq.trans hqr
  have hrt := hrs.trans hst
  have hpt := hpr.trans hrt
  have hsub {α β : ℝ} (ha : p ≤ α) (hab : α ≤ β) (hb : β ≤ t) :
      IntervalIntegrable (fun x => k x * W x) volume α β := by
    apply hi.mono_set
    rw [uIcc_of_le hab, uIcc_of_le hpt.le]
    exact Icc_subset_Icc ha hb
  have hblock {α β γ : ℝ} (ha : p ≤ α) (hab : α < β) (hbc : β < γ) (hg : γ ≤ t)
      (he : φ α ≤ φ γ) (hl : StrictAntiOn φ (Icc α β)) (hr : StrictMonoOn φ (Icc β γ)) :
      0 < ∫ x in α..γ, k x * W x := by
    have h₀ : Ioo α γ ⊆ Ioo p t := Ioo_subset_Ioo ha hg
    have hL : Ioo α β ⊆ Ioo p t := Ioo_subset_Ioo ha (hbc.le.trans hg)
    have hR : Ioo β γ ⊆ Ioo p t := Ioo_subset_Ioo (ha.trans hab.le) hg
    exact down_up hab hbc he (hc.mono (Icc_subset_Icc ha hg))
      (fun x hx => hd x (h₀ hx)) hl hr (hsub ha (hab.trans hbc).le hg)
      (fun x hx y hy => hpair x (hL hx) y (hR hy) (hx.2.trans hy.1))
      (fun x hx _ => hpos x (hR hx))
  rcases hmid.eq_or_lt with he | he
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hpr.le hrt.le)
        (hsub hpr.le hrt.le le_rfl)]
    exact add_pos (hblock le_rfl hpq hqr hrt.le he.ge h₁ h₂)
      (hblock hpr.le hrs hst le_rfl (he.le.trans hend) h₃ h₄)
  have hq := h₂ (left_mem_Icc.mpr hqr.le) (right_mem_Icc.mpr hqr.le) hqr
  have hs := h₃ (left_mem_Icc.mpr hrs.le) (right_mem_Icc.mpr hrs.le) hrs
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Ioo' hpq.le
    (hc.mono (Icc_subset_Icc le_rfl (hqr.trans hrt).le))
    (show φ r ∈ Ioo (φ q) (φ p) from ⟨hq, he⟩)
  obtain ⟨y,hy,hye⟩ := intermediate_value_Ioo hst.le
    (hc.mono (Icc_subset_Icc (hpr.trans hrs).le le_rfl))
    (show φ r ∈ Ioo (φ s) (φ t) from ⟨hs, he.trans_le hend⟩)
  have hxr := hx.2.trans hqr
  have hry := hrs.trans hy.1
  have hxt := hxr.trans hrt
  have hpy := hpr.trans hry
  have hi₁ := hblock hx.1.le hx.2 hqr hrt.le hxe.le
    (h₁.mono (Icc_subset_Icc hx.1.le le_rfl)) h₂
  have hi₂ := hblock hpr.le hrs hy.1 hy.2.le hye.ge h₃
    (h₄.mono (Icc_subset_Icc le_rfl hy.2.le))
  have hi₃ := separated hx.1 (hxr.trans hry).le hy.2 (hxe.trans hye.symm) hend hc hd
    (h₁.mono (Icc_subset_Icc le_rfl hx.2.le)) (h₄.mono (Icc_subset_Icc hy.1.le le_rfl)) hi
    (fun a ha b hb => hpair a ⟨ha.1,ha.2.trans hxt⟩ b ⟨hpy.trans hb.1,hb.2⟩
      (ha.2.trans ((hxr.trans hry).trans hb.1)))
    (fun b hb _ => hpos b ⟨hpy.trans hb.1,hb.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hpr.le hrt.le)
        (hsub hpr.le hrt.le le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hx.1.le hxt.le)
        (hsub hx.1.le hxr.le hrt.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub hpr.le hry.le hy.2.le)
        (hsub hpy.le hy.2.le le_rfl)]
  linarith only [hi₁,hi₂,hi₃]

end
end Septic.Pairing
end
