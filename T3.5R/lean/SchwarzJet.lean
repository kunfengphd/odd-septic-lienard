module

public import SchwarzLow

@[expose] public section

/-! The three-root jet supplies the signs needed for low pairing as well
as the high curvature. The joint conclusion counts the zeros of the
displacement from the two transported integrals at each upper peak. -/
open Set MeasureTheory Septic
open T35.Shape T35.SchwarzIntegral T35.SchwarzGlobal

noncomputable section
namespace T35.SchwarzJet

variable {F p q r φ : ℝ → ℝ} {ε a b c w : ℝ}

theorem low_signs (J : Jet F p q r) (ha : 0 < a) (hab : a < b)
    (hFa : F a = 0) (hFb : F b = 0) (hb : p b < 0) :
    (∀ x ∈ Ioo 0 a, F x < 0) ∧ (∀ x ∈ Ioo a b, 0 < F x) := by
  have key {u s : ℝ} (hu : 0 < u) (hus : u < s) (hs : s < b)
      (hpu : p u ≤ 0) (hps : 0 ≤ p s) : False := by
    obtain ⟨z, hz, hz'⟩ := increment J.dp (hu.trans hus) hs
    have hq : q z < 0 := by
      by_contra! h
      linarith only [hz', hb, hps, mul_nonneg (sub_pos.mpr hs).le h]
    have hqs := (J.q_mono (hu.trans hus) hz.1).trans_lt hq
    linarith only [J.p_bound hu hus, mul_neg_of_pos_of_neg (sub_pos.mpr hus) hqs, hpu, hps]
  constructor
  · intro x hx
    by_contra! h
    obtain ⟨u, hu, hu'⟩ := increment J.dP hx.1 hx.2
    obtain ⟨s, hs, hs'⟩ := increment J.dP ha hab
    apply key (hx.1.trans hu.1) (hu.2.trans hs.1) hs.2
    · by_contra! hp
      linarith only [h, hFa, hu', mul_pos (sub_pos.mpr hx.2) hp]
    · by_contra! hp
      linarith only [hFa, hFb, hs', mul_neg_of_pos_of_neg (sub_pos.mpr hab) hp]
  · intro x hx
    by_contra! h
    obtain ⟨u, hu, hu'⟩ := increment J.dP ha hx.1
    obtain ⟨s, hs, hs'⟩ := increment J.dP (ha.trans hx.1) hx.2
    apply key (ha.trans hu.1) (hu.2.trans hs.1) hs.2
    · by_contra! hp
      linarith only [h, hFa, hu', mul_pos (sub_pos.mpr hx.1) hp]
    · by_contra! hp
      linarith only [h, hFb, hs', mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) hp]

theorem low_profile (J : Jet F p q r) (hε : 0 < ε) (ha : 0 < a) (hab : a < b)
    (hFa : F a = 0) (hFb : F b = 0) (hb : p b < 0)
    (hc : ContinuousOn φ (Icc 0 (b/2)))
    (hd : ∀ x ∈ Ioo 0 (b/2), HasDerivAt φ (k ε F x) x) :
    StrictAntiOn φ (Icc 0 (a/2)) ∧ StrictMonoOn φ (Icc (a/2) (b/2)) := by
  obtain ⟨hl, hr⟩ := low_signs J ha hab hFa hFb hb
  have hab' : a/2 < b/2 := by linarith only [hab]
  have ha' : 0 < a/2 := by linarith only [ha]
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc le_rfl hab'.le))
    rw [interior_Icc]
    intro x hx
    have h := mul_pos two_pos hx.1
    rw [(hd x ⟨hx.1, hx.2.trans hab'⟩).deriv, k]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε
      (hl _ ⟨h, by linarith only [hx.2]⟩)) (Real.sqrt_pos.mpr h)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc ha'.le le_rfl))
    rw [interior_Icc]
    intro x hx
    have h := ha'.trans hx.1
    rw [(hd x ⟨h, hx.2⟩).deriv, k]
    exact div_pos (mul_pos hε (hr _ ⟨by linarith only [hx.1], by linarith only [hx.2]⟩))
      (Real.sqrt_pos.mpr (mul_pos two_pos h))

/-- The low and high pieces of one orbit, with the actual integral
identities for the axis slope and Schwarzian difference. -/
structure Transport (d t : ℝ) (φ K l l' : ℝ → ℝ) (D₁ Z₀ : ℝ) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  plus : SchwarzLow.Side 0 d φ A U
  minus : SchwarzLow.Side 0 d (-φ) B V
  high : Pair d t (-K) P Q U V
  ds : D₁ = (∫ x in d..t, l x * (U x + V x)) -
    ∫ x in 0..d, K x * SchwarzLow.weight A B U V 1 x
  zs : Z₀ = 3 * (∫ x in 0..d, K x * SchwarzLow.weight A B U V 2 x) +
    l d * density P Q U V d + ∫ x in d..t, l' x * density P Q U V x

/-- No scalar sign, low integral sign or comparison inequality is
required on the upper portion of the peak interval. -/
theorem total {I : Set ℝ} {X Y D : ℝ → ℝ}
    (J : Jet F p q r) (hF : Continuous F) (hε : 0 < ε)
    (ha : 0 < a) (hab : a < b) (hbw : b < w) (hwc : w < c)
    (hFa : F a = 0) (hFb : F b = 0) (hFc : F c = 0) (hFw : F w < 0)
    (hc : ContinuousOn φ (Icc 0 (b/2)))
    (hd : ∀ x ∈ Ioo 0 (b/2), HasDerivAt φ (k ε F x) x)
    (he : φ 0 ≤ φ (b/2)) (A : Axis I X Y D (b/2))
    (S : ∀ t ∈ I, b/2 < t →
      Transport (b/2) t φ (k ε F) (k₁ ε F p) (k₂ ε F p q)
        (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t)) :
    (marks D I).encard ≤ 3 := by
  have hb := (J.outer_slopes ha hab hbw hwc hFa hFb hFc hFw).1
  obtain ⟨hl, hr⟩ := low_profile J hε ha hab hFa hFb hb hc hd
  apply total_of_jet J hε ha hab hbw hwc hFa hFb hFc hFw A
  intro t ht hdt
  let T := S t ht hdt
  exact SchwarzLow.sectionOfPairing T.plus T.minus (by linarith only [ha] : 0 < a/2)
    (by linarith only [hab]) he hc hd hl hr
    (SchwarzLow.integrable_k (by linarith only [ha, hab]) hF) T.high T.ds T.zs

end T35.SchwarzJet

#print axioms T35.SchwarzJet.total
