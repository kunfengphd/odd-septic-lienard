import OddGain
import OddRootsHeight

/-! A negative initial profile followed by strict increase.
The derivative of the product (A + φ) U is φ U / A². This gives
a strict sign even when the initial profile changes direction.
The argument is confined to a compact interval below the peak. -/

open Set Septic Septic.Transport Rotor.OddOrbit T35.SchwarzLow
noncomputable section
namespace Rotor.OddPrefix

variable {μ : Model} {H : ℝ → ℝ} {l r z t : ℝ}
variable {φ A U : ℝ → ℝ}

theorem gain (G : ClosedGraph μ H l r) (J : Peak μ H l r z)
    (hp : OddRoots.NegativePrefix (phi μ)) (hgap : 0 ≤ r ^ 2 / 2 - l ^ 2 / 2) :
    ∃ x ∈ Ioo 0 (H z), 0 < phi μ x := by
  obtain ⟨e,he,hl,_⟩ := hp
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min he J.positive)
  exact OddGain.gain G J ⟨x,⟨hx,(lt_min_iff.mp hx').2⟩,
    hl x ⟨hx,(lt_min_iff.mp hx').1.le⟩⟩ hgap

theorem product {x : ℝ} (L : Side 0 r φ A U) (hx : x ∈ Ioo 0 r) :
    HasDerivAt ((A + φ) * U) (φ x * (U x / A x ^ 2)) x := by
  have ha := L.ap x (Ioo_subset_Icc_self hx)
  convert! (L.da x hx).mul (L.du x hx) using 1
  simp only [Pi.add_apply]
  field_simp
  ring

theorem negative (L : Side 0 r φ A U) (hc : ContinuousOn φ (Icc 0 r))
    (hr : 0 < r) (h₀ : φ 0 = 0) (h₁ : φ r = 0) (hn : ∀ x ∈ Ioo 0 r, φ x < 0) :
    A r * U r < A 0 * U 0 := by
  have hm : StrictAntiOn ((A + φ) * U) (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((L.ca.add hc).mul L.cu)
    rw [interior_Icc]
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(product L hx).deriv]
    exact mul_neg_of_neg_of_pos (hn x hx) (div_pos (L.up x hx') (pow_pos (L.ap x hx') _))
  simpa only [Pi.mul_apply,Pi.add_apply,h₀,h₁,add_zero] using
    hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

theorem positive_side (L : Side 0 r φ A U) (hc : ContinuousOn φ (Icc 0 r))
    (hr : 0 < r) (h₀ : φ 0 = 0) (h₁ : φ r = 0) (hn : ∀ x ∈ Ioo 0 r, 0 < φ x) :
    A 0 * U 0 < A r * U r := by
  have hm : StrictMonoOn ((A + φ) * U) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((L.ca.add hc).mul L.cu)
    rw [interior_Icc]
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(product L hx).deriv]
    exact mul_pos (hn x hx) (div_pos (L.up x hx') (pow_pos (L.ap x hx') _))
  simpa only [Pi.mul_apply,Pi.add_apply,h₀,h₁,add_zero] using
    hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

theorem split (hg : ∃ x ∈ Ioo 0 t, 0 < phi μ x)
    (H : OddRoots.NegativePrefix (phi μ)) :
    ∃ r ∈ Ioo 0 t, phi μ r = 0 ∧ (∀ x ∈ Ioo 0 r, phi μ x < 0) ∧
      StrictMonoOn (phi μ) (Icc r t) := by
  obtain ⟨e,he,h₁,h₂⟩ := H
  obtain ⟨x,hx,hx'⟩ := hg
  have hex : e < x := by
    by_contra! h
    exact hx'.asymm (h₁ x ⟨hx.1,h⟩)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Ioo hex.le (OddGain.phi_cont μ).continuousOn
    (show (0:ℝ) ∈ Ioo (phi μ e) (phi μ x) from ⟨h₁ e ⟨he,le_rfl⟩,hx'⟩)
  refine ⟨r,⟨he.trans hr.1,hr.2.trans hx.2⟩,hr',?_,
    h₂.mono (fun _ hy => hr.1.le.trans hy.1)⟩
  intro y hy
  rcases le_or_gt y e with h|h
  · exact h₁ y ⟨hy.1,h⟩
  exact (h₂ h.le hr.1.le hy.2).trans_eq hr'

theorem positive {u X Y : ℝ → ℝ → ℝ}
    (levels : ∀ x ∈ Ioo 0 t, Levels x t u X Y (phi μ) (k μ) (k₁ μ) (k₂ μ))
    (ha : ∀ x ∈ Ioo 0 t, Branch 0 x t X (k μ))
    (hb : ∀ x ∈ Ioo 0 t, Branch 0 x t Y (-(k μ)))
    (hg : ∃ x ∈ Ioo 0 t, 0 < phi μ x)
    (H : OddRoots.NegativePrefix (phi μ)) :
    0 < OddLowSign.Ratio X Y t := by
  obtain ⟨r,hr,hr',hn,hm⟩ := split hg H
  have S := levels r hr
  have hu := S.upper
  have rates : Rates r t (fun x => X x t) (fun x => Y x t)
      (fun x => peak X x t) (fun x => peak Y x t) (k μ) :=
    Rates.of_inverse (X := X) (Y := Y) (G := peak X) (H := peak Y)
      (fun _ hx => ⟨_,_,S.first hx⟩)
  have hx := left_mem_Ico.mpr hr.2
  have ht := OddLowSign.terminal hr.2 (OddVariation.weighted_pair hu rates)
    (fun _ hy => phi_derivative (hr.1.trans hy.1)) hm
  rw [hu.au r hx,hu.bv r hx] at ht
  have L := OddVariation.side_of_branch (φ := phi μ) (ha r hr) (hu.up r hx)
    (fun _ hy => phi_derivative hy.1)
  have R := OddVariation.side_of_branch (φ := -(phi μ)) (hb r hr) (hu.vp r hx)
    (fun _ hy => (phi_derivative hy.1).neg)
  have a := negative L (OddGain.phi_cont μ).continuousOn hr.1 (OddGain.phi_zero μ) hr' hn
  have b := positive_side R (OddGain.phi_cont μ).continuousOn.neg hr.1
    (by rw [Pi.neg_apply,OddGain.phi_zero,neg_zero]) (by rw [Pi.neg_apply,hr',neg_zero])
    (fun x hy => neg_pos.mpr (hn x hy))
  have hl := left_mem_Icc.mpr hr.1.le
  exact Real.log_pos ((one_lt_div (mul_pos (R.ap 0 hl) (R.up 0 hl))).mpr
    ((b.trans_le ht).trans a))

end Rotor.OddPrefix
end
