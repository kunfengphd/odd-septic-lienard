import OddVariation
import BranchFlow
import Pairing

/-! Strict sign of the axial logarithmic derivative ratio below a cutoff.
The paired comparison is performed on a compact subarc. On the remaining
arc only continuous traces of the variations at the peak are used. -/

open Set Filter MeasureTheory Septic Septic.Transport T35.SchwarzLow
open scoped Topology
noncomputable section
namespace Rotor.OddLowSign

variable {φ k w dw P Q A B U V : ℝ → ℝ} {u X Y : ℝ → ℝ → ℝ}
variable {t r q d e : ℝ}

def Ratio (X Y : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  Septic.Flow.ratioLog (velocity X (peak X) 0) (velocity Y (peak Y) 0)

/-- Recover the product law on an interior point of an axial panel. -/
theorem product_deriv {x : ℝ} (L : Side 0 r φ A U) (hx : x ∈ Ioo 0 r)
    (hd : HasDerivAt φ (k x) x) :
    HasDerivAt (fun a => A a * U a) (-k x * U x) x := by
  have ha := L.ap x (Ioo_subset_Icc_self hx)
  have da : HasDerivAt A (-1 / A x - k x) x := by
    simpa only [add_sub_cancel_right] using (L.da x hx).sub hd
  convert! da.fun_mul (L.du x hx) using 1
  field_simp
  ring

/-- The logarithmic difference on the truncated lower segment. -/
theorem log_transfer (hr : 0 < r) (L : Side 0 r φ A U) (R : Side 0 r (-φ) B V)
    (hd : ∀ x ∈ Ioo 0 r, HasDerivAt φ (k x) x)
    (hi : IntervalIntegrable k volume 0 r) :
    Real.log (A 0 * U 0 / (B 0 * V 0)) =
      Real.log (A r * U r / (B r * V r)) + ∫ x in (0:ℝ)..r, k x * weight A B U V 0 x := by
  have hp (x : ℝ) (hx : x ∈ Icc 0 r) := mul_pos (L.ap x hx) (L.up x hx)
  have hq (x : ℝ) (hx : x ∈ Icc 0 r) := mul_pos (R.ap x hx) (R.up x hx)
  have H (x : ℝ) (hx : x ∈ Icc 0 r) := Real.log_div (hp x hx).ne' (hq x hx).ne'
  rw [H 0 (left_mem_Icc.mpr hr.le),H r (right_mem_Icc.mpr hr.le)]
  refine neg_ftc (f := fun x => Real.log (A x * U x) - Real.log (B x * V x))
    hr.le (((L.ca.mul L.cu).log (fun x hx => (hp x hx).ne')).sub
      ((R.ca.mul R.cu).log (fun x hx => (hq x hx).ne'))) ?_
    (T35.SchwarzBridge.weight_int hr.le L R hi 0)
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have ha := L.ap x hx'
  have hb := R.ap x hx'
  have hu := L.up x hx'
  have hv := R.up x hx'
  have d₁ := product_deriv (k := k) L hx (hd x hx)
  have d₂ := product_deriv (k := -k) R hx (hd x hx).neg
  convert! (d₁.log (hp x hx').ne').sub (d₂.log (hq x hx').ne') using 1
  simp only [weight,Pi.neg_apply,neg_neg,pow_zero,zero_add,pow_one]
  field_simp
  ring

/-- At the peak, separate differentiability of the two speeds is not needed. -/
theorem terminal (hrt : r < t) (H : T35.SchwarzIntegral.Pair r t (-k) P Q U V)
    (hd : ∀ x ∈ Ioo r t, HasDerivAt φ (k x) x)
    (hm : StrictMonoOn φ (Icc r t)) : Q r ≤ P r := by
  have hk (x : ℝ) (hx : x ∈ Ioo r t) : 0 ≤ k x := by
    rw [← (hd x hx).deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hm.monotoneOn.derivWithin_nonneg
  have ha : AntitoneOn P (Icc r t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) H.a.trace
    · rw [interior_Icc]
      exact fun x hx => (H.da x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(H.da x hx).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hk x hx))
        (H.a.speed x (Ioo_subset_Ico_self hx))
  have hb : MonotoneOn Q (Icc r t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) H.b.trace
    · rw [interior_Icc]
      exact fun x hx => (H.db x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(H.db x hx).deriv,Pi.neg_apply,neg_neg]
      exact mul_nonneg (hk x hx) (H.b.speed x (Ioo_subset_Ico_self hx))
  exact (hb (left_mem_Icc.mpr hrt.le) (right_mem_Icc.mpr hrt.le) hrt.le).trans
    (H.meet.symm.le.trans (ha (left_mem_Icc.mpr hrt.le) (right_mem_Icc.mpr hrt.le) hrt.le))

section

variable (levels : ∀ x ∈ Ioo 0 t, Levels x t u X Y φ k w dw)
    (ha : ∀ x ∈ Ioo 0 t, Branch 0 x t X k)
    (hb : ∀ x ∈ Ioo 0 t, Branch 0 x t Y (-k))
    (hc : ContinuousOn φ (Icc 0 t))
    (hd : ∀ x ∈ Ioo 0 t, HasDerivAt φ (k x) x)
    (hi : IntervalIntegrable k volume 0 t)
include levels ha hb hc hd hi

/-- Split off a rising terminal arc after the last return to the base profile. -/
theorem truncated (hr : r ∈ Ioo 0 t) (htail : StrictMonoOn φ (Icc r t))
    (paired : ∀ {A B U V : ℝ → ℝ}, Side 0 r φ A U → Side 0 r (-φ) B V →
      ContinuousOn φ (Icc 0 r) → (∀ x ∈ Ioo 0 r, HasDerivAt φ (k x) x) →
      IntervalIntegrable k volume 0 r →
      0 < ∫ x in (0:ℝ)..r, k x * weight A B U V 0 x) : 0 < Ratio X Y t := by
  have H := levels r hr
  have hu := H.upper
  have rates : Rates r t (fun x => X x t) (fun x => Y x t)
      (fun x => peak X x t) (fun x => peak Y x t) k :=
    Rates.of_inverse (X := X) (Y := Y) (G := peak X) (H := peak Y)
      (fun _ hx => ⟨_,_,H.first hx⟩)
  have hx := left_mem_Ico.mpr hr.2
  have ht := terminal hr.2 (OddVariation.weighted_pair hu rates)
    (fun x hx => hd x ⟨hr.1.trans hx.1,hx.2⟩) htail
  rw [hu.au r hx,hu.bv r hx] at ht
  have dr (x : ℝ) (hx : x ∈ Ioo 0 r) := hd x ⟨hx.1,hx.2.trans hr.2⟩
  have L := OddVariation.side_of_branch (ha r hr) (hu.up r hx) dr
  have R := OddVariation.side_of_branch (φ := -φ) (hb r hr) (hu.vp r hx)
    (fun x hx => (dr x hx).neg)
  have ir : IntervalIntegrable k volume 0 r := by
    apply hi.mono_set
    rw [uIcc_of_le hr.1.le,uIcc_of_le (hr.1.trans hr.2).le]
    exact Icc_subset_Icc le_rfl hr.2.le
  have h₁ := log_transfer hr.1 L R dr ir
  have h₂ := paired L R (hc.mono (Icc_subset_Icc le_rfl hr.2.le)) dr ir
  refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos ?_ h₂) h₁.symm
  exact Real.log_nonneg ((one_le_div (mul_pos (hu.bp r hx) (hu.vp r hx))).mpr ht)

/-- One descending and one rising segment, with a strict gain in profile. -/
theorem low_positive (hq : 0 < q) (hqt : q < t)
    (hl : StrictAntiOn φ (Icc 0 q)) (hr : StrictMonoOn φ (Icc q t))
    (he : φ 0 < φ t) : 0 < Ratio X Y t := by
  have hq₀ := hl (left_mem_Icc.mpr hq.le) (right_mem_Icc.mpr hq.le) hq
  obtain ⟨r,hr',heq⟩ := intermediate_value_Ioo hqt.le (hc.mono (Icc_subset_Icc hq.le le_rfl))
    (show φ 0 ∈ Ioo (φ q) (φ t) from ⟨hq₀,he⟩)
  apply truncated levels ha hb hc hd hi (r := r) ⟨hq.trans hr'.1,hr'.2⟩
    (hr.mono (Icc_subset_Icc hr'.1.le le_rfl))
  intro A B U V L R cr dr ir
  exact positive L R hq hr'.1 heq.symm.le cr dr hl
    (hr.mono (Icc_subset_Icc le_rfl hr'.2.le)) ir 0

/-- Two valleys with no gain at the intermediate crest. -/
theorem two_pairs_positive (hq : 0 < q) (hqd : q < d) (hde : d < e) (het : e < t)
    (h₁ : StrictAntiOn φ (Icc 0 q)) (h₂ : StrictMonoOn φ (Icc q d))
    (h₃ : StrictAntiOn φ (Icc d e)) (h₄ : StrictMonoOn φ (Icc e t))
    (hm : φ d ≤ φ 0) (he : φ 0 < φ t) : 0 < Ratio X Y t := by
  have hₑ := (hq.trans hqd).trans hde
  have he₀ := (h₃ (left_mem_Icc.mpr hde.le) (right_mem_Icc.mpr hde.le) hde).trans_le hm
  obtain ⟨r,hr,heq⟩ := intermediate_value_Ioo het.le (hc.mono (Icc_subset_Icc hₑ.le le_rfl))
    (show φ 0 ∈ Ioo (φ e) (φ t) from ⟨he₀,he⟩)
  have hr₀ := hₑ.trans hr.1
  apply truncated levels ha hb hc hd hi (r := r) ⟨hr₀,hr.2⟩
    (h₄.mono (Icc_subset_Icc hr.1.le le_rfl))
  intro A B U V L R cr dr ir
  apply Septic.Pairing.two_pairs hq hqd hde hr.1 hm heq.symm.le cr dr h₁ h₂ h₃
    (h₄.mono (Icc_subset_Icc le_rfl hr.2.le)) (T35.SchwarzBridge.weight_int hr₀.le L R ir 0)
  · intro x hx y hy hxy h
    have hx' := Ioo_subset_Icc_self hx
    have hy' := Ioo_subset_Icc_self hy
    exact add_lt_add (L.increase cr hx' hy' hxy h 0)
      (R.increase cr.neg hx' hy' hxy (congrArg Neg.neg h) 0)
  · intro x hx
    have h := Ioo_subset_Icc_self hx
    exact add_nonneg (div_pos (pow_pos (L.up x h) _) (pow_pos (L.ap x h) _)).le
      (div_pos (pow_pos (R.up x h) _) (pow_pos (R.ap x h) _)).le

end

end Rotor.OddLowSign
end
