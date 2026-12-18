import DClosed
import SharpOddLive

/-! Closedness for the nonpositive locus is needed only at positive
heights.  The physical two-hit domain need not itself be closed. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

def low (m : ℝ → Model) (p : ℝ × ℝ) := live (m p.1) p.2 ∧ E (m p.1) p.2 ≤ 0
def neg (m : ℝ → Model) (p : ℝ × ℝ) := live (m p.1) p.2 ∧ E (m p.1) p.2 < 0
def data (m : ℝ → Model) (p : ℝ × ℝ) : Data := (knobs (m p.1),p.2)

structure Sweep (m : ℝ → Model) : Prop where
  admissible : ∀ p, Admissible (m p)
  regime : ∀ p ≥ 0, 0 ≤ (m p).c
  initial : ∀ t > 0, live (m 0) t
  fixed : ∀ p q, (m p).tail = (m q).tail
  params : Continuous (fun p => knobs (m p))
  slope : ∀ p t, live (m p) t → 0 < deriv (fun u => E (m u) t) p
  inc : ∀ p q, p ≤ q → ∀ x > 0, force (m p) x ≤ force (m q) x
  start : ∀ p > 0, ∃ d > 0, ∀ x ∈ Ioo 0 d, 0 < force (m p) x
  last : ∃ P > 0, ∀ x > 0, 0 ≤ force (m P) x
  floor : ∃ B ≥ 0, ∀ x > 0, 0 ≤ force (m 0) x + B
  far : ∀ B : ℝ, ∃ D > 0, ∀ x ≥ D, x + B < force (m 0) x

variable {m : ℝ → Model} {p : ℝ × ℝ} {c t d : ℝ}

theorem Sweep.data_cont (g : Sweep m) : Continuous (data m) :=
  (g.params.comp continuous_fst).prodMk continuous_snd

theorem Sweep.en_eq (g : Sweep m) (c : ℝ) :
    (fun p : ℝ × ℝ => E (m p.1) p.2) = energy (m c).tail ∘ data m := by
  funext p
  unfold E OddAxis.D
  rw [g.fixed p.1 c]
  rfl

theorem Sweep.open_at (g : Sweep m) (hp : live (m p.1) p.2) :
    (∀ᶠ q : ℝ × ℝ in 𝓝 p, live (m q.1) q.2) ∧
      ContinuousAt (fun q : ℝ × ℝ => E (m q.1) q.2) p := by
  have hh : data m p ∈ domain (m p.1).tail := hp
  rw [g.en_eq p.1]
  refine ⟨?_,(energy_analytic _ _ hh).continuousAt.comp g.data_cont.continuousAt⟩
  filter_upwards [g.data_cont.continuousAt.eventually
    ((domain_open _).mem_nhds hh)] with q hq
  change data m q ∈ domain (m q.1).tail
  rwa [g.fixed q.1 p.1]

theorem Sweep.neg_open (g : Sweep m) : IsOpen {p | neg m p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨ha,hb⟩ := g.open_at (p := p) hp.1
  exact ha.and (hb.eventually (gt_mem_nhds hp.2))

theorem Sweep.live_limit (g : Sweep m) (hc : 0 ≤ p.1) (ht : 0 < p.2)
    (h : ∃ᶠ q in 𝓝 p, low m q) : live (m p.1) p.2 := by
  rcases hc.eq_or_lt with he | hc
  · rw [← he]
    exact g.initial _ ht
  obtain ⟨r,hr,hf⟩ := g.start _ (half_pos hc)
  have hu := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  obtain ⟨d,hd,he⟩ := exists_between (lt_min hr hu)
  obtain ⟨hdr,hdt⟩ := lt_min_iff.mp he
  let b := min d (force (m (p.1/2)) d)
  have hb : 0 < b := lt_min hd (hf d ⟨hd,hdr⟩)
  have hz : ContinuousAt (fun q : ℝ × ℝ => z0 (m q.1) q.2) p := by
    have hh : (fun q : ℝ × ℝ => z0 (m q.1) q.2) = peak (m p.1).tail ∘ data m := by
      funext q
      unfold z0
      rw [g.fixed q.1 p.1]
      rfl
    rw [hh]
    exact (peak_smooth (p := data m p) _ ht).continuousAt.comp g.data_cont.continuousAt
  have hv : ContinuousAt (fun q : ℝ × ℝ => Real.sqrt (2*q.2)) p := by fun_prop
  have h' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.1/2 < q.1 ∧ d < Real.sqrt (2*q.2) :=
    (continuousAt_fst.eventually (lt_mem_nhds (half_lt_self hc))).and
      (hv.eventually (lt_mem_nhds hdt))
  apply frequent_live (m := fun q : ℝ × ℝ => m q.1) (v := Prod.snd) ht hz.tendsto
    (fun _ => g.fixed _ _) hb (min_le_left _ _)
  exact (h.and_eventually h').mono fun q hq =>
    ⟨hq.1.1,hq.1.2,hq.2.2,(min_le_right _ _).trans (g.inc _ _ hq.2.1.le d hd),
      fun u hu => (hf u ⟨hu.1,hu.2.trans hdr⟩).le.trans (g.inc _ _ hq.2.1.le u hu.1)⟩

theorem Sweep.closed_at (g : Sweep m) (hc : 0 ≤ p.1) (ht : 0 < p.2)
    (h : ∃ᶠ q in 𝓝 p, low m q) : low m p := by
  have hl := g.live_limit hc ht h
  refine ⟨hl,?_⟩
  by_contra! he
  obtain ⟨q,hq,hq'⟩ := (h.and_eventually ((g.open_at hl).2.eventually (lt_mem_nhds he))).exists
  exact hq.2.not_gt hq'

theorem Sweep.closed_on (g : Sweep m) {K : Set (ℝ × ℝ)} (hk : IsClosed K)
    (hi : ∀ p ∈ K, 0 ≤ p.1 ∧ 0 < p.2) : IsClosed (K ∩ {q | low m q}) := by
  apply isClosed_of_closure_subset
  intro p hp
  have hm : p ∈ K := closure_minimal inter_subset_left hk hp
  have h := hi p hm
  exact ⟨hm,g.closed_at h.1 h.2 ((mem_closure_iff_frequently.mp hp).mono fun _ hx => hx.2)⟩

end Rotor.DGlobal
end
