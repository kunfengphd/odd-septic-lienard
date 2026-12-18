import OddCycles

/-! Appendix D4, including equality at the intermediate crest.
If the second critical height of the profile has nonpositive value,
every candidate peak lies beyond the third one. The two pairs of
oppositely oriented profile segments then give strict positivity of
the logarithmic derivative ratio throughout the candidate domain. -/
open Set Septic T35.SchwarzGlobal
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t a b z : ℝ} {g : ℝ → ℝ}

/-- The profile is nonpositive through the second valley. The
intermediate crest may equal the axial value. -/
theorem before_second_valley {q d e : ℝ}
    (J : OddRoots.FourIntervals (phi μ) q d e) (hm : phi μ d ≤ 0)
    {x : ℝ} (hx : x ∈ Icc 0 e) : phi μ x ≤ 0 := by
  rcases le_or_gt x q with h|h
  · exact (J.left.antitoneOn (left_mem_Icc.mpr J.pos.le) ⟨hx.1,h⟩ hx.1).trans_eq (phi_zero μ)
  rcases le_or_gt x d with h'|h'
  · exact (J.inner.monotoneOn ⟨h.le,h'⟩ (right_mem_Icc.mpr J.first.le) h').trans hm
  · exact (J.outer.antitoneOn (left_mem_Icc.mpr J.second.le) ⟨h'.le,hx.2⟩ h'.le).trans hm

theorem candidate.nonpositive_crest (h : candidate μ t)
    (H : OddRoots.Three (polynomial μ) g a b z) (hm : phi μ (b/2) ≤ 0) :
    0 < Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t := by
  have J : OddRoots.FourIntervals (phi μ) (a/2) (b/2) (z/2) :=
    OddRoots.Three.intervals μ.positive H
  obtain ⟨x,hx,hx'⟩ := h.2
  have hzx : z/2 < x := by
    by_contra! h'
    exact hx'.not_ge (before_second_valley J hm ⟨hx.1.le,h'⟩)
  have hzt := hzx.trans hx.2
  have hp := hx'.trans (J.right hzx.le hzt.le hx.2)
  rw [h.1.ratio_eq]
  exact OddLowSign.two_pairs_positive (fun _ hy => h.1.levels hy)
    (fun _ hy => (h.1.branches hy).1) (fun _ hy => (h.1.branches hy).2)
    (OddGain.phi_cont μ).continuousOn (fun _ hy => phi_derivative hy.1)
    (OddGain.integrable μ h.1.hits.1.le) J.pos J.first J.second hzt J.left J.inner J.outer
    (J.right.mono Icc_subset_Ici_self) (hm.trans_eq (phi_zero μ).symm) ((phi_zero μ).trans_lt hp)

theorem candidate.nonpositive_crest_deriv (h : candidate μ t)
    (H : OddRoots.Three (polynomial μ) g a b z) (hm : phi μ (b/2) ≤ 0) :
    0 < deriv (E μ) t := by
  obtain ⟨hx,hy,hd⟩ := OddAxis.regular h.1
  unfold E
  rw [hd.deriv,sub_pos]
  by_contra! hc
  exact (h.nonpositive_crest H hm).not_ge
    (Real.log_nonpos (div_pos hx.pos hy.pos).le ((div_le_one hy.pos).mpr hc))

/-- A repeated zero contradicts the derivative sign. For two distinct
zeros the whole interval between them lies in the candidate domain. -/
theorem nonpositive_crest_bound (H : OddRoots.Three (polynomial μ) g a b z)
    (hm : phi μ (b/2) ≤ 0) :
    (marks (E μ) {s | live μ s}).encard ≤ 1 := by
  by_contra! hn
  have h₂ : ((2 : ℕ) : ℕ∞) ≤ (marks (E μ) {s | live μ s}).encard :=
    (show (1 : ℕ∞) + 1 ≤ _ from Order.add_one_le_of_lt hn)
  obtain ⟨v,hv⟩ := choose_marks h₂
  have h := marked_pair (hv 0) (hv 1) (v.strictMono (by decide))
  have ha : candidate μ (ofLex (v 0)).1 :=
    live.candidate_of_before h.lo H.pos H.before h.za.ge
  have hb : candidate μ (ofLex (v 1)).1 :=
    live.candidate_of_before h.hi H.pos H.before h.zb.ge
  rcases h.le.eq_or_lt with he|hlt
  · exact (ha.nonpositive_crest_deriv H hm).ne' (h.twice he)
  have sub := (candidate_connected (live_interval μ)).out ha hb
  have hmono : StrictMonoOn (E μ) (Icc (ofLex (v 0)).1 (ofLex (v 1)).1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun _ hx => (live.energy_analytic (sub hx).1).continuousAt.continuousWithinAt
    · exact fun _ hx => candidate.nonpositive_crest_deriv (sub (interior_subset hx)) H hm
  exact (hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).ne
    (h.za.trans h.zb.symm)

theorem nonpositive_crest_cycles (H : OddRoots.Three (polynomial μ) g a b z)
    (hm : phi μ (b/2) ≤ 0) : (cycleMarks μ).encard ≤ 1 := by
  have hb := nonpositive_crest_bound H hm
  rw [cycle_count,order_count (hb.trans (by norm_num))]
  exact hb

/-- In particular a crest tangent to the axial level still permits
at most one periodic orbit counted with full analytic multiplicity. -/
theorem equality_case (H : OddRoots.Three (polynomial μ) g a b z)
    (hm : phi μ (b/2) = 0) :
    (∀ t, candidate μ t →
      0 < Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t) ∧
    (cycleMarks μ).encard ≤ 1 :=
  ⟨fun _ h => h.nonpositive_crest H hm.le,nonpositive_crest_cycles H hm.le⟩

end Rotor.OddOrbit
end
