import DSweep

/-! Downward continuation at fixed height. The derivative sign alone
would not exclude a gap in the physical domain. Closedness at a limit
of nonpositive values supplies the missing endpoint. -/
open Set Filter SignType
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {m : ℝ → Model} {t c a : ℝ}

theorem signs {f : ℝ → ℝ} (hz : f c = 0) (hd : 0 < deriv f c) :
    (∀ᶠ x in 𝓝[<] c, f x < 0) ∧ ∀ᶠ x in 𝓝[>] c, 0 < f x := by
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  constructor
  · filter_upwards [nhdsWithin_le_nhds hh,self_mem_nhdsWithin] with x he (hx : x < c)
    rw [← sign_eq_neg_one_iff,he,sign_eq_neg_one_iff]
    exact sub_neg.mpr hx
  · filter_upwards [nhdsWithin_le_nhds hh,self_mem_nhdsWithin] with x he (hx : c < x)
    rw [← sign_eq_one_iff,he,sign_eq_one_iff]
    exact sub_pos.mpr hx

theorem Sweep.below (g : Sweep m) (h : low m (c,t)) :
    ∀ᶠ x in 𝓝[<] c, neg m (x,t) := by
  have hc : ContinuousAt (fun x => (x,t)) c := continuousAt_id.prodMk continuousAt_const
  rcases h.2.eq_or_lt with hz|ht
  · have hh := signs (f := fun u => E (m u) t) (c := c) hz (g.slope _ _ h.1)
    have ha := hc.eventually (g.open_at (p := (c,t)) h.1).1
    exact (ha.filter_mono nhdsWithin_le_nhds).and hh.1
  · exact (hc.eventually (g.neg_open.eventually_mem (show (c,t) ∈ {p | neg m p} from
      ⟨h.1,ht⟩))).filter_mono nhdsWithin_le_nhds

theorem Sweep.descend (g : Sweep m) (h : low m (c,t)) (ha : 0 ≤ a) (hac : a < c) :
    neg m (a,t) := by
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hac)).and (g.below h)).exists
  have hK : IsCompact (Icc a v ∩ {x | ¬neg m (x,t)}) :=
    isCompact_Icc.inter_right (g.neg_open.isClosed_compl.preimage
      (show Continuous (fun x => (x,t)) from continuous_id.prodMk continuous_const))
  obtain ⟨u,hu,hmax⟩ := hK.exists_isGreatest ⟨a,left_mem_Icc.mpr hv.1.le,hn⟩
  have huv := hu.1.2.lt_of_ne (by rintro rfl; exact hu.2 hv')
  have hh : ∀ᶠ x in 𝓝[>] u, neg m (x,t) := by
    filter_upwards [Ioo_mem_nhdsGT huv] with x hx
    exact of_not_not fun hne => hx.1.not_ge (hmax ⟨⟨hu.1.1.trans hx.1.le,hx.2.le⟩,hne⟩)
  have ht : 0 < t := (show live (m c) t from h.1).hits.1
  have hw : low m (u,t) := by
    apply g.closed_at (ha.trans hu.1.1) ht
    intro he
    have hh' := (show ContinuousAt (fun x => (x,t)) u from
      continuousAt_id.prodMk continuousAt_const).eventually he
    obtain ⟨x,hx,hx'⟩ := (hh.and (hh'.filter_mono nhdsWithin_le_nhds)).exists
    exact hx' ⟨hx.1,hx.2.le⟩
  have hz : E (m u) t = 0 := le_antisymm hw.2 (le_of_not_gt fun hlt => hu.2 ⟨hw.1,hlt⟩)
  obtain ⟨x,hx,hx'⟩ := (hh.and (signs (f := fun w => E (m w) t) (c := u)
    hz (g.slope _ _ hw.1)).2).exists
  exact hx.2.asymm hx'

end Rotor.DGlobal
end
