import OddPhase
import OddAxis
import OddPrefix

/-! Work on the open part of the physical two-hit domain on which
the profile has already gained height.  For a negative linear coefficient
and a high tail, every nonnegative energy displacement lies in this set. -/
open Set Filter Septic Septic.Transport T35.SchwarzGlobal
open scoped Topology ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t a b z : ℝ} {g : ℝ → ℝ}

def candidate (μ : Model) (t : ℝ) : Prop :=
  live μ t ∧ ∃ x ∈ Ioo 0 t, 0 < phi μ x

theorem candidate_open (μ : Model) : IsOpen {s | candidate μ s} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨ht,x,hx,hp⟩
  filter_upwards [ht.near,Ioi_mem_nhds hx.2] with s hs hx'
  exact ⟨hs,x,⟨hx.1,hx'⟩,hp⟩

theorem candidate_connected (hi : {s | live μ s}.OrdConnected) :
    {s | candidate μ s}.OrdConnected := by
  constructor
  rintro a ⟨ha,x,hx,hp⟩ b hb t ht
  exact ⟨hi.out ha hb.1 ht,x,⟨hx.1,hx.2.trans_le ht.1⟩,hp⟩

/-- Axis velocities agree on a neighbourhood, so the identification
persists under the differentiations in the Schwarzian expression. -/
theorem live.velocity_eq (h : live μ t) :
    OddAxis.X μ.tail (knobs μ) =ᶠ[𝓝 t] velocity (A μ) (peak (A μ)) 0 ∧
    OddAxis.Y μ.tail (knobs μ) =ᶠ[𝓝 t] velocity (B μ) (peak (B μ)) 0 := by
  have ha : A μ 0 =ᶠ[𝓝 t] (fun s => AnalyticFlow.upper μ.tail (knobs μ,s)) :=
    h.near.mono fun _ hs => hs.axis.1
  have hb : B μ 0 =ᶠ[𝓝 t] -(fun s => AnalyticFlow.lower μ.tail (knobs μ,s)) :=
    h.near.mono fun _ hs => hs.axis.2
  constructor
  · filter_upwards [ha,ha.deriv] with s hs hd
    exact (congrArg₂ (· * ·) hs hd).symm
  · filter_upwards [hb,hb.deriv] with s hs hd
    unfold OddAxis.Y OddAxis.velocity velocity peak
    rw [hs,hd,Pi.neg_apply,deriv.neg,neg_mul_neg]

theorem live.ratio_eq (h : live μ t) :
    Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t =
    OddLowSign.Ratio (A μ) (B μ) t := by
  unfold Flow.ratioLog
  rw [h.velocity_eq.1.eq_of_nhds,h.velocity_eq.2.eq_of_nhds]
  rfl

theorem live.candidate_of_before (h : live μ t) (ha : 0 < a)
    (hf : ∀ x ∈ Ioo 0 a, polynomial μ x < 0)
    (hd : 0 ≤ OddAxis.D μ.tail (knobs μ) t) : candidate μ t := by
  have G := h.moving.family
  have hgap : 0 ≤ (Yp μ (L μ t) t) ^ 2 / 2 - (Yp μ (R μ t) t) ^ 2 / 2 := by
    rw [← sub_div]
    exact hd
  have hg := OddGain.gain_of_before G.graph G.peak ha hf hgap
  rw [height_at_peak h.excursion] at hg
  exact ⟨h,hg⟩

theorem live.candidate (h : live μ t) (hl : OddRoots.High μ.tail) (hc : μ.c < 0)
    (hd : 0 ≤ OddAxis.D μ.tail (knobs μ) t) : candidate μ t := by
  have hf : Continuous (polynomial μ) := by
    have hh := (OddJet.smooth_T μ.tail).continuous
    unfold polynomial OddJet.P
    fun_prop
  have hn : polynomial μ 0 < 0 := (OddRoots.at_zero hl μ.a μ.b μ.c).trans_lt hc
  have hi : ∀ᶠ x in 𝓝 (0:ℝ), polynomial μ x < 0 :=
    hf.continuousAt.eventually (gt_mem_nhds hn)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hi
  apply h.candidate_of_before hr _ hd
  intro x hx
  exact hr' (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hx.1] using hx.2)

theorem candidate.low (h : candidate μ t) (H : OddRoots.Three (polynomial μ) g a b z)
    (ht : t ≤ b/2) :
    0 < Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t := by
  rw [h.1.ratio_eq]
  exact OddGain.low (fun _ hx => h.1.levels hx) (fun _ hx => (h.1.branches hx).1)
    (fun _ hx => (h.1.branches hx).2) h.2 H.pos H.before H.gap ht

theorem candidate.prefix (h : candidate μ t) (H : OddRoots.NegativePrefix (phi μ)) :
    0 < Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t := by
  rw [h.1.ratio_eq]
  exact OddPrefix.positive (fun _ hx => h.1.levels hx) (fun _ hx => (h.1.branches hx).1)
    (fun _ hx => (h.1.branches hx).2) h.2 H

theorem live.candidate_of_prefix (h : live μ t) (H : OddRoots.NegativePrefix (phi μ))
    (hd : 0 ≤ OddAxis.D μ.tail (knobs μ) t) : OddOrbit.candidate μ t := by
  have G := h.moving.family
  have hgap : 0 ≤ (Yp μ (L μ t) t) ^ 2 / 2 - (Yp μ (R μ t) t) ^ 2 / 2 := by
    rw [← sub_div]
    exact hd
  have hg := OddPrefix.gain G.graph G.peak H hgap
  rw [height_at_peak h.excursion] at hg
  exact ⟨h,hg⟩

theorem candidate.prefix_deriv (h : candidate μ t) (H : OddRoots.NegativePrefix (phi μ)) :
    0 < deriv (OddAxis.D μ.tail (knobs μ)) t := by
  obtain ⟨hx,hy,hd⟩ := OddAxis.regular h.1
  rw [hd.deriv,sub_pos]
  have hl := h.prefix H
  by_contra! hc
  exact hl.not_ge (Real.log_nonpos (div_pos hx.pos hy.pos).le ((div_le_one hy.pos).mpr hc))

/-- All marked roots are retained, including the marks for repeated roots. -/
theorem marks_live (hl : OddRoots.High μ.tail) (hc : μ.c < 0) :
    marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s} =
    marks (OddAxis.D μ.tail (knobs μ)) {s | candidate μ s} := by
  ext p
  constructor
  · intro hp
    have h : live μ (ofLex p).1 := hp.1
    exact ⟨h.candidate hl hc (marked_root hp).ge,hp.2⟩
  · exact fun hp => ⟨hp.1.1,hp.2⟩

/-- The negative-prefix case has at most one marked root.
The proof allows an empty two-hit domain. -/
theorem prefix_total (hi : {s | live μ s}.OrdConnected) (H : OddRoots.NegativePrefix (phi μ)) :
    (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard ≤ 1 := by
  by_contra! hn
  have h₂ : ((2 : ℕ) : ℕ∞) ≤ (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard :=
    (show (1 : ℕ∞) + 1 ≤ _ from Order.add_one_le_of_lt hn)
  obtain ⟨v,hv⟩ := choose_marks h₂
  have h := marked_pair (hv 0) (hv 1) (v.strictMono (by decide))
  have ha : candidate μ (ofLex (v 0)).1 :=
    live.candidate_of_prefix h.lo H h.za.ge
  have hb : candidate μ (ofLex (v 1)).1 :=
    live.candidate_of_prefix h.hi H h.zb.ge
  rcases h.le.eq_or_lt with he|hlt
  · exact (ha.prefix_deriv H).ne' (h.twice he)
  have sub := (candidate_connected hi).out ha hb
  have hm : StrictMonoOn (OddAxis.D μ.tail (knobs μ))
      (Icc (ofLex (v 0)).1 (ofLex (v 1)).1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun _ hx => (OddAxis.regular (sub hx).1).2.2.continuousAt.continuousWithinAt
    · exact fun _ hx => candidate.prefix_deriv (sub (interior_subset hx)) H
  exact (hm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).ne (h.za.trans h.zb.symm)

end Rotor.OddOrbit
end
