module

public import SignCases
public import Pairing

/-!
# The low integrals and the cutoff at the middle turn

The derivative k can be singular at the base, and C₀ can be singular at
the peak. Their integrability is obtained from separate continuous
primitives and a single interior cut. No estimate at either endpoint
is assumed.
-/

@[expose] public section
open Set MeasureTheory
namespace Septic.LowProfile
open Septic.Physical Septic.Profile Septic.Pairing Septic.Classification
noncomputable section

variable {ε a b c l r z p q d e t : ℝ} {u : ℝ → ℝ}
  {A B U V : ℝ → ℝ → ℝ}

theorem integrable_k (hp : 0 ≤ p) (hpd : p ≤ d) :
    IntervalIntegrable (k ε a b c) volume p d := by
  have hi : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (2*x)) volume p d := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun x : ℝ => Real.sqrt (2*x)) (by fun_prop) ?_ ?_
    · rw [min_eq_left hpd, max_eq_right hpd]
      exact fun _ hx => sqrt_derivative (hp.trans_lt hx.1)
    · exact fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h : ContinuousOn (fun x => ε * P a b c (2*x)) (uIcc p d) := by
    unfold P
    fun_prop
  unfold k
  simpa only [← mul_div_assoc, mul_one] using hi.continuousOn_mul h

/-- Data on a compact segment below the peak. -/
structure CompactArc (ε a b c : ℝ) (u : ℝ → ℝ) (l r z : ℝ)
    (A B U V : ℝ → ℝ → ℝ) (t p d : ℝ) : Prop where
  seg : Segment 1 ε a b c u l r z A B U V t p d
  Ac : ContinuousOn (fun x => A x t) (Icc p d)
  Bc : ContinuousOn (fun x => B x t) (Icc p d)
  Uc : ContinuousOn (fun x => U x t) (Icc p d)
  Vc : ContinuousOn (fun x => V x t) (Icc p d)
  Ap : ∀ x ∈ Icc p d, 0 < A x t
  Bp : ∀ x ∈ Icc p d, 0 < B x t

theorem CompactArc.integrable (D : CompactArc ε a b c u l r z A B U V t p d)
    (hp : 0 ≤ p) (hpd : p ≤ d) (j : ℕ) :
    IntervalIntegrable (fun x => k ε a b c x * C j A B U V t x) volume p d := by
  refine (integrable_k hp hpd).mul_continuousOn ?_
  rw [uIcc_of_le hpd]
  exact ((D.Uc.pow j).div (D.Ac.pow (j+1))
    (fun x hx => (pow_pos (D.Ap x hx) _).ne')).add
    ((D.Vc.pow j).div (D.Bc.pow (j+1)) (fun x hx => (pow_pos (D.Bp x hx) _).ne'))

theorem CompactArc.positive (D : CompactArc ε a b c u l r z A B U V t p d)
    (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d)
    (he : phi ε a b c p ≤ phi ε a b c d)
    (hleft : StrictAntiOn (phi ε a b c) (Icc p q))
    (hright : StrictMonoOn (phi ε a b c) (Icc q d)) (j : ℕ) :
    0 < ∫ x in p..d, k ε a b c x * C j A B U V t x := by
  have S : Segment j ε a b c u l r z A B U V t p d :=
    ⟨D.seg.peak, D.seg.sections, fun _ => D.seg.velocity one_ne_zero⟩
  exact S.down_up hp hpq hqd he hleft hright (D.integrable hp (hpq.trans hqd).le j)

/-- The three strict signs at the cutoff use one and the same segment. -/
theorem CompactArc.H012 (D : CompactArc ε a b c u l r z A B U V t p d)
    (hε : 0 < ε) (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hmid : phi ε a b c p ≤ phi ε a b c d) :
    (0 < ∫ x in p..d, k ε a b c x * (1 / A x t + 1 / B x t)) ∧
    (0 < ∫ x in p..d, k ε a b c x * (U x t / A x t ^ 2 + V x t / B x t ^ 2)) ∧
    (0 < ∫ x in p..d, k ε a b c x * (U x t ^ 2 / A x t ^ 3 + V x t ^ 2 / B x t ^ 3)) := by
  obtain ⟨h₁,h₂,_⟩ := three_monotonicity hε hp hpq hqd hde hq hd he
  have h := D.positive hp hpq hqd hmid h₁ h₂
  exact ⟨by simpa only [C,pow_zero,zero_add,pow_one] using h 0,
    by simpa only [C,pow_one] using h 1, h 2⟩

/-- Only the inverse distances are required up to the top. -/
structure BaseArc (ε a b c : ℝ) (u : ℝ → ℝ) (l r z : ℝ)
    (A B U V : ℝ → ℝ → ℝ) (t p : ℝ) : Prop where
  seg : Segment 0 ε a b c u l r z A B U V t p t
  Ac : ContinuousOn (fun x => A x t) (Icc p t)
  Bc : ContinuousOn (fun x => B x t) (Icc p t)
  Ap : 0 < A p t
  Bp : 0 < B p t
  Ad : ∀ x ∈ Ioo p t, HasDerivAt (fun v => A v t) (-1 / A x t - k ε a b c x) x
  Bd : ∀ x ∈ Ioo p t, HasDerivAt (fun v => B v t) (-1 / B x t + k ε a b c x) x

theorem BaseArc.weight (D : BaseArc ε a b c u l r z A B U V t p)
    (hpt : p ≤ t) : IntervalIntegrable (C 0 A B U V t) volume p t := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x => -(A x t + B x t)) ?_ ?_ ?_
  · rw [uIcc_of_le hpt]
    exact (D.Ac.add D.Bc).neg
  · rw [min_eq_left hpt, max_eq_right hpt]
    intro x hx
    convert! ((D.Ad x hx).fun_add (D.Bd x hx)).neg using 1
    simp only [C,pow_zero,zero_add,pow_one]
    ring
  · rw [min_eq_left hpt, max_eq_right hpt]
    exact fun _ hx => (D.seg.positive hx).le

theorem BaseArc.integrable (D : BaseArc ε a b c u l r z A B U V t p)
    (hp : 0 ≤ p) (hpt : p < t) :
    IntervalIntegrable (fun x => k ε a b c x * C 0 A B U V t x) volume p t := by
  obtain ⟨s,hps,hst⟩ := exists_between hpt
  have hsub := Icc_subset_Icc (le_refl p) hst.le
  have hpos (x) (hx : x ∈ Icc p s) : 0 < A x t ∧ 0 < B x t := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]
      exact ⟨D.Ap,D.Bp⟩
    have W := D.seg.sections x ⟨h, hx.2.trans_lt hst⟩
    exact ⟨W.ap,W.bp⟩
  have hi : IntervalIntegrable (fun x => k ε a b c x * C 0 A B U V t x) volume p s := by
    refine (integrable_k hp hps.le).mul_continuousOn ?_
    rw [uIcc_of_le hps.le]
    unfold C
    simp only [pow_zero,zero_add,pow_one]
    exact (continuousOn_const.div (D.Ac.mono hsub) (fun x hx => (hpos x hx).1.ne')).add
      (continuousOn_const.div (D.Bc.mono hsub) (fun x hx => (hpos x hx).2.ne'))
  have hw : IntervalIntegrable (C 0 A B U V t) volume s t := by
    apply (D.weight hpt.le).mono_set
    rw [uIcc_of_le hst.le, uIcc_of_le hpt.le]
    exact Icc_subset_Icc hps.le le_rfl
  refine hi.trans (hw.continuousOn_mul ?_)
  rw [uIcc_of_le hst.le]
  exact fun _ hx => (k_derivative ((hp.trans_lt hps).trans_le hx.1)).continuousAt.continuousWithinAt


theorem CompactArc.negative (D : CompactArc ε a b c u l r z A B U V t p d)
    (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d)
    (he : phi ε a b c d ≤ phi ε a b c p)
    (hleft : StrictMonoOn (phi ε a b c) (Icc p q))
    (hright : StrictAntiOn (phi ε a b c) (Icc q d)) (j : ℕ) :
    (∫ x in p..d, k ε a b c x * C j A B U V t x) < 0 := by
  have S : Segment j ε a b c u l r z A B U V t p d :=
    ⟨D.seg.peak, D.seg.sections, fun _ => D.seg.velocity one_ne_zero⟩
  exact S.up_down hp hpq hqd he hleft hright (D.integrable hp (hpq.trans hqd).le j)

/-- Cutoff for one turn, also used for the initial pair of three turns. -/
theorem BaseArc.down_up (D : BaseArc ε a b c u l r z A B U V t p)
    (hp : 0 ≤ p) (hpq : p < q)
    (hleft : StrictAntiOn (phi ε a b c) (Icc p q))
    (hright : StrictMonoOn (phi ε a b c) (Icc q t))
    (hpos : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x) :
    0 < ∫ x in p..t, k ε a b c x * C 0 A B U V t x := by
  obtain ⟨x,hx,h⟩ := hpos
  have hqx : q < x := by
    by_contra! hle
    exact h.not_ge (hleft (left_mem_Icc.mpr hpq.le) ⟨hx.1.le,hle⟩ hx.1).le
  have hqt := hqx.trans hx.2
  have hxt := hright ⟨hqx.le,hx.2.le⟩ (right_mem_Icc.mpr hqt.le) hx.2
  exact D.seg.down_up hp hpq hqt (h.trans hxt).le hleft hright
    (D.integrable hp (hpq.trans hqt))

/-- In the two-turn case, below the second turn the sign is reversed. -/
theorem BaseArc.up_down (D : BaseArc ε a b c u l r z A B U V t p)
    (hp : 0 ≤ p) (hpq : p < q)
    (hleft : StrictMonoOn (phi ε a b c) (Icc p q))
    (hright : StrictAntiOn (phi ε a b c) (Icc q t))
    (hneg : ∃ x ∈ Ioo p t, phi ε a b c x < phi ε a b c p) :
    (∫ x in p..t, k ε a b c x * C 0 A B U V t x) < 0 := by
  obtain ⟨x,hx,h⟩ := hneg
  have hqx : q < x := by
    by_contra! hle
    exact h.not_ge (hleft (left_mem_Icc.mpr hpq.le) ⟨hx.1.le,hle⟩ hx.1).le
  have hqt := hqx.trans hx.2
  have hxt := hright ⟨hqx.le,hx.2.le⟩ (right_mem_Icc.mpr hqt.le) hx.2
  exact D.seg.up_down hp hpq hqt (hxt.trans h).le hleft hright
    (D.integrable hp (hpq.trans hqt))

/-- A negative excursion forces the last minimum below the base. -/
theorem below_base (hpq : p < q) (hqd : q < d)
    (h₁ : StrictMonoOn (phi ε a b c) (Icc p q))
    (h₂ : StrictAntiOn (phi ε a b c) (Icc q d))
    (h₃ : StrictMonoOn (phi ε a b c) (Ici d))
    (hneg : ∃ x ∈ Ioo p t, phi ε a b c x < phi ε a b c p) :
    phi ε a b c d < phi ε a b c p := by
  obtain ⟨x,hx,h⟩ := hneg
  rcases le_total x q with hle | hge
  · exact ((h₁ (left_mem_Icc.mpr hpq.le) ⟨hx.1.le,hle⟩ hx.1).not_ge h.le).elim
  rcases le_total x d with hle | hge'
  · exact (h₂.antitoneOn ⟨hge,hle⟩ (right_mem_Icc.mpr hqd.le) hle).trans_lt h
  · exact (h₃.monotoneOn self_mem_Ici hge' hge').trans_lt h

/-- If the intermediate maximum is at or below the starting level,
a positive excursion must occur on the final increasing branch. -/
theorem BaseArc.two_pairs (D : BaseArc ε a b c u l r z A B U V t p)
    (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (h₁ : StrictAntiOn (phi ε a b c) (Icc p q))
    (h₂ : StrictMonoOn (phi ε a b c) (Icc q d))
    (h₃ : StrictAntiOn (phi ε a b c) (Icc d e))
    (h₄ : StrictMonoOn (phi ε a b c) (Ici e))
    (hmid : phi ε a b c d ≤ phi ε a b c p)
    (hpos : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x) :
    0 < ∫ x in p..t, k ε a b c x * C 0 A B U V t x := by
  obtain ⟨x,hx,h⟩ := hpos
  have hex : e < x := by
    by_contra! hxe
    rcases le_total x q with hle | hge
    · exact h.not_ge (h₁ (left_mem_Icc.mpr hpq.le) ⟨hx.1.le,hle⟩ hx.1).le
    rcases le_total x d with hle | hge'
    · exact h.not_ge ((h₂.monotoneOn ⟨hge,hle⟩ (right_mem_Icc.mpr hqd.le) hle).trans hmid)
    · exact h.not_ge ((h₃.antitoneOn (left_mem_Icc.mpr hde.le) ⟨hge',hxe⟩ hge').trans hmid)
  have het := hex.trans hx.2
  have hend := h.trans (h₄ hex.le het.le hx.2)
  have hc : Continuous (phi ε a b c) := by unfold phi F; fun_prop
  exact Pairing.two_pairs hpq hqd hde het hmid hend.le hc.continuousOn
    (fun _ hy => phi_derivative (hp.trans_lt hy.1)) h₁ h₂ h₃
    (h₄.mono Icc_subset_Ici_self) (D.integrable hp (hx.1.trans hx.2))
    (fun _ hy _ hw => D.seg.ordered hy hw) (fun _ hy => (D.seg.positive hy).le)

/-- A nonpositive full integral at an eligible peak in the three-turn
case implies both the strict main-case inequality and the strict cutoff. -/
theorem BaseArc.cutoff (D : BaseArc ε a b c u l r z A B U V t p)
    (hε : 0 < ε) (hp : 0 ≤ p) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hpos : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x)
    (hL : (∫ x in p..t, k ε a b c x * C 0 A B U V t x) ≤ 0) :
    phi ε a b c p < phi ε a b c d ∧ d < t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := three_monotonicity hε hp hpq hqd hde hq hd he
  constructor
  · exact lt_of_not_ge fun h => hL.not_gt (D.two_pairs hp hpq hqd hde h₁ h₂ h₃ h₄ h hpos)
  · exact lt_of_not_ge fun h => hL.not_gt (D.down_up hp hpq h₁
      (h₂.mono (Icc_subset_Icc le_rfl h)) hpos)


end
end Septic.LowProfile
end
