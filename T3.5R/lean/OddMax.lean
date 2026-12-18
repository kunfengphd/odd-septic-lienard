import OddFoldCurve

/-! A quadratic maximum has a pair of level crossings inside every
prescribed neighborhood for all sufficiently close lower levels. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.OddRotate

theorem max_pairs {C : ℝ → ℝ} {t : ℝ} {S : Set ℝ} (ha : AnalyticAt ℝ C t)
    (hd : deriv C t = 0) (h₂ : deriv (deriv C) t < 0) (hs : S ∈ 𝓝 t) :
    (∀ᶠ c in 𝓝[<] (C t), ∃ x ∈ S, ∃ y ∈ S, x < t ∧ t < y ∧ C x = c ∧ C y = c) ∧
    ∀ᶠ x in 𝓝 t, C x ≤ C t := by
  have hm : ∀ᶠ x in 𝓝 t, C x ≤ C t :=
    isLocalMax_of_deriv_deriv_neg h₂ hd ha.continuousAt
  refine ⟨?_,hm⟩
  obtain ⟨a,b,ht,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((eventually_mem_set.mpr hs).and (ha.eventually_analyticAt.and hm))
  have hi : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b := isOpen_Ioo.eventually_mem ht
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg h₂ hd
  have hl : ∀ᶠ x in 𝓝[<] t, 0 < deriv C x :=
    deriv_pos_left_of_sign_deriv (nhdsWithin_le_nhds hsign)
  have hr : ∀ᶠ x in 𝓝[>] t, deriv C x < 0 :=
    deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  have strict (x : ℝ) (hx : x ∈ Ioo a b) (hn : deriv C x ≠ 0) : C x < C t := by
    apply (show C x ≤ C t from (hI hx).2.2).lt_of_ne
    intro he
    have hmax : IsLocalMax C x := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with s hs'
      exact (show C s ≤ C t from (hI hs').2.2).trans_eq he.symm
    exact hn hmax.deriv_eq_zero
  obtain ⟨l,hl',hl'',dl⟩ := ((hi.filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin).and hl)).exists
  obtain ⟨r,hr',hr'',dr⟩ := ((hi.filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin).and hr)).exists
  have hLt : C l < C t := strict _ hl' dl.ne'
  have hRt : C r < C t := strict _ hr' dr.ne
  have hc : ContinuousOn C (Ioo a b) :=
    fun _ h => (hI h).2.1.continuousAt.continuousWithinAt
  have hs₁ : Icc l t ⊆ Ioo a b := fun _ h => ⟨hl'.1.trans_le h.1,h.2.trans_lt ht.2⟩
  have hs₂ : Icc t r ⊆ Ioo a b := fun _ h => ⟨ht.1.trans_le h.1,h.2.trans_lt hr'.2⟩
  filter_upwards [Ioo_mem_nhdsLT (max_lt hLt hRt)] with c hc'
  obtain ⟨x,hx,hcx⟩ := intermediate_value_Ioo hl''.le (hc.mono hs₁)
    (show c ∈ Ioo (C l) (C t) from ⟨(le_max_left _ _).trans_lt hc'.1,hc'.2⟩)
  obtain ⟨y,hy,hcy⟩ := intermediate_value_Ioo' hr''.le (hc.mono hs₂)
    (show c ∈ Ioo (C r) (C t) from ⟨(le_max_right _ _).trans_lt hc'.1,hc'.2⟩)
  exact ⟨x,(hI (hs₁ (Ioo_subset_Icc_self hx))).1,y,(hI (hs₂ (Ioo_subset_Icc_self hy))).1,
    hx.2,hy.1,hcx,hcy⟩

end Rotor.OddRotate
end
