import OddRootsLow
import OddNegative
import SmallCount

/-! The two-root bound of Appendix D1 on the full physical peak domain.
Only the scalar upward-crossing lemma is used from the septic count.
Every height, branch, derivative and admissibility condition below is
that of the arbitrary odd model. -/
open Set Filter Septic T35.SchwarzGlobal
open scoped Topology ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t q d l r z : ℝ} {H : ℝ → ℝ}

/-- At a nonpositive gap, the occurrence of a positive value forces a
negative value somewhere below the peak. -/
theorem loss (G : ClosedGraph μ H l r) (J : Peak μ H l r z)
    (hpos : ∃ x ∈ Ioo 0 (H z), 0 < phi μ x) (hgap : r ^ 2 / 2 - l ^ 2 / 2 ≤ 0) :
    ∃ x ∈ Ioo 0 (H z), phi μ x < 0 := by
  by_contra! h
  have hn (x : ℝ) (hx : x ∈ Icc 0 (H z)) : 0 ≤ phi μ x := by
    have hs : IsClosed {x : ℝ | 0 ≤ phi μ x} := isClosed_le continuous_const (OddGain.phi_cont μ)
    have hh := closure_minimal (show Ioo 0 (H z) ⊆ {x : ℝ | 0 ≤ phi μ x} from
      fun y hy => h y hy) hs
    rw [closure_Ioo J.positive.ne] at hh
    exact hh hx
  let E (y : ℝ) := H y + y ^ 2 / 2
  have dE (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt E (phi μ (H y)) y := by
    convert! (G.interior y hy).2.add (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    norm_num
  have hm : MonotoneOn E (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (G.cont.add ((continuousOn_id.pow 2).div_const 2))
    · rw [interior_Icc]
      exact fun y hy => (dE y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      change 0 ≤ deriv E y
      rw [(dE y hy).deriv]
      apply hn _ ⟨(G.interior y hy).1.le,?_⟩
      by_cases he : y = z
      · exact he ▸ le_rfl
      exact (J.maximum y (Ioo_subset_Icc_self hy) he).le
  have hed : E r ≤ E l := by
    simpa only [E,G.lower,G.upper,zero_add] using sub_nonpos.mp hgap
  have eqE (y : ℝ) (hy : y ∈ Icc l r) : E y = E l :=
    le_antisymm ((hm hy (right_mem_Icc.mpr G.ordered.le) hy.2).trans hed)
      (hm (left_mem_Icc.mpr G.ordered.le) hy hy.1)
  obtain ⟨x,hx,hx'⟩ := hpos
  obtain ⟨y,⟨hy,he⟩,_⟩ := J.lowerHit x hx
  have hy' : y ∈ Ioo l r := ⟨hy.1,hy.2.trans J.inside.2⟩
  have hconst : HasDerivAt E 0 y := (hasDerivAt_const y (E l)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hy').mono fun p hp => eqE p (Ioo_subset_Icc_self hp))
  have zero := (dE y hy').unique hconst
  rw [he] at zero
  exact hx'.ne' zero

def hasLoss (μ : Model) (t : ℝ) : Prop := live μ t ∧ ∃ x ∈ Ioo 0 t, phi μ x < 0

theorem loss_open (μ : Model) : IsOpen {s | hasLoss μ s} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨ht,x,hx,hp⟩
  filter_upwards [ht.near,Ioi_mem_nhds hx.2] with s hs hx'
  exact ⟨hs,x,⟨hx.1,hx'⟩,hp⟩

theorem loss_connected (μ : Model) : {s | hasLoss μ s}.OrdConnected := by
  constructor
  rintro a ⟨ha,x,hx,hp⟩ b hb t ht
  exact ⟨(live_interval μ).out ha hb.1 ht,x,⟨hx.1,hx.2.trans_le ht.1⟩,hp⟩

theorem live.loss_of_zero (h : live μ t) (hq : 0 < q) (hm : StrictMonoOn (phi μ) (Icc 0 q))
    (hd : OddAxis.D μ.tail (knobs μ) t = 0) : hasLoss μ t := by
  have G := h.moving.family
  have hgap : (Yp μ (L μ t) t) ^ 2 / 2 - (Yp μ (R μ t) t) ^ 2 / 2 ≤ 0 := by
    rw [← sub_div]
    exact hd.le
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hq G.peak.positive)
  have h₁ := (lt_min_iff.mp hx').1
  have hp := (phi_zero μ).symm.trans_lt (hm ⟨le_rfl,hq.le⟩ ⟨hx.le,h₁.le⟩ hx)
  have hg := loss G.graph G.peak ⟨x,⟨hx,(lt_min_iff.mp hx').2⟩,hp⟩ hgap
  rw [height_at_peak h.excursion] at hg
  exact ⟨h,hg⟩

theorem hasLoss.up (h : hasLoss μ t) (hq : 0 < q) (hqd : q < d)
    (hl : StrictMonoOn (phi μ) (Icc 0 q)) (hr : StrictAntiOn (phi μ) (Icc q d))
    (hi : StrictMonoOn (phi μ) (Ici d)) (hk : k μ d = 0)
    (hp : ∀ x > d, 0 < k₁ μ x)
    (hz : Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t = 0) :
    0 < deriv (Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ))) t := by
  have ht := h.1
  have hdt : d < t := by
    by_contra! he
    rw [ht.ratio_eq] at hz
    exact (OddRoots.before_turn (fun _ hx => ht.levels hx) (fun _ hx => (ht.branches hx).1)
      (fun _ hx => (ht.branches hx).2) hq hl (hr.mono (Icc_subset_Icc le_rfl he)) h.2).ne hz
  have he : phi μ d ≤ phi μ 0 := by
    obtain ⟨x,hx,hx'⟩ := h.2
    have hqx : q < x := by
      by_contra! h'
      exact hx'.not_ge ((phi_zero μ).symm.trans_le
        (hl ⟨le_rfl,hq.le⟩ ⟨hx.1.le,h'⟩ hx.1).le)
    rw [phi_zero]
    apply le_trans _ hx'.le
    rcases le_total x d with h'|h'
    · exact hr.antitoneOn ⟨hqx.le,h'⟩ ⟨hqd.le,le_rfl⟩ h'
    · exact hi.monotoneOn self_mem_Ici h' h'
  have hg : Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ))
      =ᶠ[𝓝 t] OddLowSign.Ratio (A μ) (B μ) := ht.near.mono (fun _ hs => hs.ratio_eq)
  rw [hg.deriv_eq]
  exact OddRoots.after_turn (fun _ hx => ht.levels hx) (fun _ hx => (ht.branches hx).1)
    (fun _ hx => (ht.branches hx).2) hq hqd hdt hk hl hr he hp
    (fun _ hx => (k₂_continuous μ ((hq.trans hqd).trans_le hx.1)).continuousWithinAt)

theorem two_by_loss (hq : 0 < q) (hm : StrictMonoOn (phi μ) (Icc 0 q))
    (up : ∀ t, hasLoss μ t →
      Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t = 0 →
      0 < deriv (Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ))) t) :
    (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard ≤ 2 := by
  by_contra! hn
  have h₃ : ((3 : ℕ) : ℕ∞) ≤ (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard :=
    (show (2 : ℕ∞) + 1 ≤ _ from Order.add_one_le_of_lt hn)
  obtain ⟨v,hv⟩ := choose_marks h₃
  have hm' (i : Fin 3) : v i ∈ marks (OddAxis.D μ.tail (knobs μ)) {s | hasLoss μ s} :=
    ⟨live.loss_of_zero (hv i).1 hq hm (marked_root (hv i)),(hv i).2⟩
  have H := marked_three (hm' 0) (hm' 1) (hm' 2)
    (v.strictMono (by decide)) (v.strictMono (by decide))
  exact two_of_upward (loss_connected μ) (loss_open μ)
    (fun _ h => (OddAxis.regular h.1).2.2.continuousAt.continuousWithinAt)
    (fun _ h => (OddAxis.regular h.1).1) (fun _ h => (OddAxis.regular h.1).2.1)
    (fun _ h => (OddAxis.regular h.1).2.2.deriv) up H

/-- D1 for all admissible high tails, over the whole physical two-hit domain. -/
theorem nonnegative_bound (hl : OddRoots.High μ.tail) (hne : OddRoots.poly μ.tail ≠ 0)
    (hc : 0 ≤ μ.c) :
    (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard ≤ 2 := by
  rcases OddRoots.positive_intervals μ.positive
    (OddRoots.classify_nonneg hl hne μ.shape μ.a μ.b μ.c hc) with
    H|H|⟨a,b,H,h₁,h₂,h₃,h₄⟩
  · apply two_by_loss zero_lt_one (H.mono Icc_subset_Ici_self)
    rintro t ⟨_,x,hx,hx'⟩ _
    exact (hx'.not_ge ((phi_zero μ).symm.trans_le (H self_mem_Ici hx.1.le hx.1).le)).elim
  · exact (prefix_total (live_interval μ) (H.prefix_negative (phi_zero μ))).trans (by norm_num)
  · have hk : k μ (b/2) = 0 := by
      change T35.Shape.k μ.ε (OddJet.P μ.tail μ.a μ.b μ.c) (b/2) = 0
      rw [T35.Shape.k,mul_div_cancel₀ _ two_ne_zero,H.hit',mul_zero,zero_div]
    have hab : a/2 < b/2 := by linarith [H.order]
    exact two_by_loss (half_pos H.pos) h₁
      (fun _ ht => ht.up (half_pos H.pos) hab h₁ h₂ h₃ hk h₄)

end Rotor.OddOrbit
end
