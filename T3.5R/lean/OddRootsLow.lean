import OddPrefix

/-! Appendix D1 in peak height. Before the last turning height, a
negative attained value gives a strictly negative logarithmic ratio.
Beyond that turn, the logarithmic derivative is strictly positive. -/
open Set MeasureTheory Septic.Transport Rotor.OddOrbit T35.SchwarzLow
noncomputable section
namespace Rotor.OddRoots

variable {μ : Model} {X Y u : ℝ → ℝ → ℝ} {t q d r : ℝ}
variable {A B U V φ K : ℝ → ℝ}

theorem reversed_terminal {P Q : ℝ → ℝ} (hrt : r < t)
    (H : T35.SchwarzIntegral.Pair r t (-K) P Q U V)
    (hd : ∀ x ∈ Ioo r t, HasDerivAt φ (K x) x)
    (hm : StrictAntiOn φ (Icc r t)) : P r ≤ Q r := by
  apply OddLowSign.terminal (φ := -φ) (k := -K) (U := V) (V := U) hrt _
    (fun x hx => (hd x hx).neg) (fun _ hx _ hy h => neg_lt_neg (hm hx hy h))
  refine ⟨H.b,H.a,H.meet.symm,?_,?_⟩
  · exact fun x hx => H.db x hx
  · intro x hx
    simpa only [Pi.neg_apply,neg_neg] using H.da x hx

theorem negative_weight (L : Side 0 d φ A U) (R : Side 0 d (-φ) B V)
    (hq : 0 < q) (hqd : q < d) (he : φ d ≤ φ 0)
    (hc : ContinuousOn φ (Icc 0 d)) (hd : ∀ x ∈ Ioo 0 d, HasDerivAt φ (K x) x)
    (hl : StrictMonoOn φ (Icc 0 q)) (hr : StrictAntiOn φ (Icc q d))
    (hi : IntervalIntegrable K volume 0 d) :
    (∫ x in (0:ℝ)..d, K x * C₁ A B U V x) < 0 := by
  have L' : Side 0 d (-(-φ)) A U := by rwa [neg_neg]
  have h := T35.SchwarzLow.positive (k := -K) R L' hq hqd (neg_le_neg he)
    hc.neg (fun x hx => (hd x hx).neg) (fun _ hx _ hy h => neg_lt_neg (hl hx hy h))
    (fun _ hx _ hy h => neg_lt_neg (hr hx hy h)) hi.neg 1
  have heq : (fun x => (-K) x * weight B A V U 1 x) =
      (fun x => -(K x * C₁ A B U V x)) := by
    funext x
    simp only [weight,C₁,pow_one,Pi.neg_apply,neg_mul]
    rw [add_comm]
  rw [heq,intervalIntegral.integral_neg] at h
  exact neg_pos.mp h

theorem lower_panel (hd : 0 < d) (hX : Branch 0 d t X K)
    (hY : Branch 0 d t Y (-K)) (hx : 0 < peak X d t) (hy : 0 < peak Y d t)
    (df : ∀ x ∈ Ioo 0 d, HasDerivAt φ (K x) x) (hi : IntervalIntegrable K volume 0 d) :
    Lower 0 d t (fun x => X x t) (fun x => Y x t)
      (fun x => peak X x t) (fun x => peak Y x t) K (velocity X (peak X)) (velocity Y (peak Y)) := by
  have ha := hX.panel hx
  have hb := hY.panel hy
  have L := OddVariation.side_of_branch hX hx df
  have R := OddVariation.side_of_branch (φ := -φ) hY hy (fun x h => (df x h).neg)
  have hw := T35.SchwarzBridge.weight_int hd.le L R hi
  refine ⟨hd,ha.reg,hb.reg,ha.traces.1.sub hb.traces.1,ha.traces.2.sub hb.traces.2,
    ?_,hw 2,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · simpa only [weight,C₁,pow_one] using hw 1
  · intro x h
    exact Jet.of_laws (κ := K x) (X := X) (W := peak X) (ha.smooth x h) (ha.laws x h)
  · intro x h
    have hj := Jet.of_laws (κ := (-K) x) (X := Y) (W := peak Y) (hb.smooth x h) (hb.laws x h)
    simp only [Pi.neg_apply,neg_neg,neg_mul,mul_neg] at hj
    exact hj

section
variable (levels : ∀ x ∈ Ioo 0 t, Levels x t u X Y (phi μ) (k μ) (k₁ μ) (k₂ μ))
    (ha : ∀ x ∈ Ioo 0 t, Branch 0 x t X (k μ))
    (hb : ∀ x ∈ Ioo 0 t, Branch 0 x t Y (-(k μ)))
include levels ha hb

theorem before_turn (hq : 0 < q)
    (hl : StrictMonoOn (phi μ) (Icc 0 q)) (hr : StrictAntiOn (phi μ) (Icc q t))
    (hn : ∃ x ∈ Ioo 0 t, phi μ x < 0) : OddLowSign.Ratio X Y t < 0 := by
  obtain ⟨x,hx,hx'⟩ := hn
  have hqx : q < x := by
    by_contra! h
    exact hx'.not_ge (((OddGain.phi_zero μ).symm.trans_lt
      (hl ⟨le_rfl,hq.le⟩ ⟨hx.1.le,h⟩ hx.1))).le
  have hp := (OddGain.phi_zero μ).symm.trans_lt
    (hl ⟨le_rfl,hq.le⟩ ⟨hq.le,le_rfl⟩ hq)
  obtain ⟨r,hr',he⟩ := intermediate_value_Ioo' hqx.le (OddGain.phi_cont μ).continuousOn
    (show (0:ℝ) ∈ Ioo (phi μ x) (phi μ q) from ⟨hx',hp⟩)
  have h : r ∈ Ioo 0 t := ⟨hq.trans hr'.1,hr'.2.trans hx.2⟩
  have hp' (y : ℝ) (hy : y ∈ Ioo 0 r) : 0 < phi μ y := by
    rcases le_or_gt y q with a|a
    · exact (OddGain.phi_zero μ).symm.trans_lt (hl ⟨le_rfl,hq.le⟩ ⟨hy.1.le,a⟩ hy.1)
    exact he.symm.trans_lt (hr ⟨a.le,(hy.2.trans h.2).le⟩ ⟨hr'.1.le,h.2.le⟩ hy.2)
  have S := levels r h
  have hu := S.upper
  have rates : Rates r t (fun x => X x t) (fun x => Y x t)
      (fun x => peak X x t) (fun x => peak Y x t) (k μ) :=
    Rates.of_inverse (X := X) (Y := Y) (G := peak X) (H := peak Y)
      (fun _ hy => ⟨_,_,S.first hy⟩)
  have hx₀ := left_mem_Ico.mpr h.2
  have ht := reversed_terminal h.2 (OddVariation.weighted_pair hu rates)
    (fun _ hy => phi_derivative (h.1.trans hy.1))
    (hr.mono (Icc_subset_Icc hr'.1.le le_rfl))
  rw [hu.au r hx₀,hu.bv r hx₀] at ht
  have L := OddVariation.side_of_branch (φ := phi μ) (ha r h) (hu.up r hx₀)
    (fun _ hy => phi_derivative hy.1)
  have R := OddVariation.side_of_branch (φ := -(phi μ)) (hb r h) (hu.vp r hx₀)
    (fun _ hy => (phi_derivative hy.1).neg)
  have a := OddPrefix.positive_side L (OddGain.phi_cont μ).continuousOn h.1 (OddGain.phi_zero μ) he hp'
  have b := OddPrefix.negative R (OddGain.phi_cont μ).continuousOn.neg h.1
    (by rw [Pi.neg_apply,OddGain.phi_zero,neg_zero]) (by rw [Pi.neg_apply,he,neg_zero])
    (fun y hy => neg_neg_of_pos (hp' y hy))
  have h₀ := left_mem_Icc.mpr h.1.le
  have hB := mul_pos (R.ap 0 h₀) (R.up 0 h₀)
  exact Real.log_neg (div_pos (mul_pos (L.ap 0 h₀) (L.up 0 h₀)) hB)
    ((div_lt_one hB).mpr ((a.trans_le ht).trans b))

theorem after_turn (hq : 0 < q) (hqd : q < d) (hdt : d < t) (hk : k μ d = 0)
    (hl : StrictMonoOn (phi μ) (Icc 0 q)) (hr : StrictAntiOn (phi μ) (Icc q d))
    (he : phi μ d ≤ phi μ 0) (hp : ∀ x > d, 0 < k₁ μ x)
    (hc : ContinuousOn (k₂ μ) (Icc d t)) :
    0 < deriv (OddLowSign.Ratio X Y) t := by
  have hd := hq.trans hqd
  have h : d ∈ Ioo 0 t := ⟨hd,hdt⟩
  have S := levels d h
  have H := S.upper
  have hx := left_mem_Ico.mpr hdt
  have df (x : ℝ) (hy : x ∈ Ioo 0 d) := phi_derivative (μ := μ) hy.1
  have hi := OddGain.integrable μ hd.le
  have L := lower_panel hd (ha d h) (hb d h) (H.up d hx) (H.vp d hx) df hi
  have ha' := OddVariation.side_of_branch (ha d h) (H.up d hx) df
  have hb' := OddVariation.side_of_branch (φ := -(phi μ)) (hb d h) (H.vp d hx)
    (fun x hy => (df x hy).neg)
  have hneg := negative_weight ha' hb' hq hqd he (OddGain.phi_cont μ).continuousOn df hl hr hi
  obtain ⟨a',b'⟩ := S.matching hd (ha d h) (hb d h)
  have O := Ordinate.of_chart H S.charts hk a' b'
  have hw : ContinuousOn (k₁ μ) (Icc d t) :=
    fun _ hy => (k₁_derivative (hd.trans_le hy.1)).continuousAt.continuousWithinAt
  have hpos : 0 ≤ ∫ x in d..t, k₁ μ x * (peak X x t + peak Y x t) := by
    obtain ⟨hu,hv,_⟩ := H.integrable
    have hint := (hu.add hv).continuousOn_mul (g := k₁ μ)
      (by rw [uIcc_of_le hdt.le]; exact hw)
    apply T35.SchwarzIntegral.nonneg hdt.le hint
    intro x hy
    exact (mul_pos (hp x hy.1) (add_pos (H.up x (Ioo_subset_Ico_self hy))
      (H.vp x (Ioo_subset_Ico_self hy)))).le
  unfold OddLowSign.Ratio
  rw [L.transport.2,(O.transport H hw hc).2]
  exact sub_pos.mpr (hneg.trans_le hpos)

end
end Rotor.OddRoots
end
