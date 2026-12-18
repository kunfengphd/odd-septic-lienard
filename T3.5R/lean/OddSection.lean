import OddOrders
import OddRightOrder
import HalfMap

/-! The full return acts on the positive ordinate section. Its analytical
multiplicity is compared with the counted displacement in the peak variable. -/
open Set Filter Septic.ReturnMap T35.SchwarzGlobal
open scoped Topology ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t s : ℝ}

def twoHits (μ : Model) : Set ℝ := {s ∈ starts μ | nextHit μ s ∈ starts μ}
def Δ (μ : Model) := Septic.ReturnMap.displacement (nextHit μ)
def E (μ : Model) := OddAxis.D μ.tail (knobs μ)
def axisGap (μ : Model) (t : ℝ) := AnalyticFlow.displacement μ.tail (knobs μ,t)

theorem live.energy_analytic (h : live μ t) : AnalyticAt ℝ (E μ) t :=
  OddAxis.slice (AnalyticFlow.energy_analytic μ.tail _ h)

theorem live.gap_analytic (h : live μ t) : AnalyticAt ℝ (axisGap μ) t :=
  OddAxis.slice (AnalyticFlow.displacement_analytic μ.tail _ h)

theorem live.germ (h : live μ t) : nextHit μ ∘ α μ =ᶠ[𝓝 t] β μ :=
  h.near.mono fun _ hs => hs.next

theorem live.hit_analytic (h : live μ t) : AnalyticAt ℝ (nextHit μ) (α μ t) :=
  (analyticAt_comp_iff_of_deriv_ne_zero h.α_analytic h.α_deriv.ne').mp
    (h.β_analytic.congr h.germ.symm)

theorem next_analytic (h : s ∈ starts μ) : AnalyticAt ℝ (nextHit μ) s := by
  rw [starts_eq_range] at h
  obtain ⟨t,ht,rfl⟩ := h
  exact live.hit_analytic ht

theorem return_analytic (h : s ∈ twoHits μ) : AnalyticAt ℝ (Δ μ) s :=
  ((next_analytic h.2).comp (next_analytic h.1)).sub analyticAt_id

theorem live.zero (h : live μ t) : E μ t = 0 ↔ α μ t = β μ t := by
  rw [show E μ t = AnalyticFlow.energy μ.tail (knobs μ,t) from rfl,
    AnalyticFlow.energy_zero_iff h,(AnalyticFlow.endpoints h).2.2.2.2]
  exact eq_neg_iff_add_eq_zero.symm

theorem to_regular {f : ℝ → ℝ} (h : AnalyticAt ℝ f t) : Regular f t :=
  ⟨h.eventually_analyticAt.mono fun _ hs => hs.differentiableAt,
    h.deriv.eventually_analyticAt.mono fun _ hs => hs.differentiableAt,
    h.deriv.deriv.differentiableAt⟩

theorem live.return_test (h : live μ t) (he : α μ t = β μ t) :
    SameOrder (Δ μ) (α μ t) (E μ) t := by
  refine return_order (to_regular h.α_analytic) (to_regular h.β_analytic)
    (to_regular h.hit_analytic) h.α_pos h.α_deriv h.β_deriv he h.germ ?_
  filter_upwards with s
  unfold E OddAxis.D AnalyticFlow.energy α β
  rw [neg_sq]

theorem live.return_weight (h : live μ t) (he : α μ t = β μ t) :
    weight (Δ μ) (α μ t) = weight (E μ) t := by
  have e := h.return_test he
  have hz := h.zero.mpr he
  have hr := e.zero.mpr hz
  unfold weight
  rw [ite_eq_left hz,ite_eq_left hr]
  by_cases h₁ : deriv (Δ μ) (α μ t) = 0
  · rw [ite_eq_left h₁,ite_eq_left ((e.one hr).mp h₁)]
    by_cases h₂ : deriv (deriv (Δ μ)) (α μ t) = 0
    · rw [ite_eq_left h₂,ite_eq_left ((e.two hr h₁).mp h₂)]
      simp only [e.three hr h₁ h₂]
    · rw [ite_eq_right h₂,ite_eq_right (mt (e.two hr h₁).mpr h₂)]
  · rw [ite_eq_right h₁,ite_eq_right (mt (e.one hr).mpr h₁)]

theorem matched (h : s ∈ twoHits μ) (hz : Δ μ s = 0) : nextHit μ s = s :=
  (matched_on (A := id) (B := nextHit μ) (t := s) (next_strict μ) h.1 h.2 rfl hz).symm

def relabel (μ : Model) (p : ℝ ×ₗ ℕ) : ℝ ×ₗ ℕ :=
  toLex (α μ (ofLex p).1,(ofLex p).2)

theorem mark_image (μ : Model) :
    relabel μ '' marks (E μ) {t | live μ t} = marks (Δ μ) (twoHits μ) := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    have h : live μ (ofLex p).1 := hp.1
    have he := h.zero.mp (marked_root hp)
    have hf := h.next.trans he.symm
    change α μ (ofLex p).1 ∈ twoHits μ ∧ (ofLex p).2 < weight (Δ μ) (α μ (ofLex p).1)
    rw [h.return_weight he]
    exact ⟨⟨h.start,by rw [hf]; exact h.start⟩,hp.2⟩
  · intro q hq
    have hs := hq.1.1
    rw [starts_eq_range] at hs
    obtain ⟨t,ht,he⟩ := hs
    have h : live μ t := ht
    have hm := matched hq.1 (marked_root hq)
    rw [← he,h.next] at hm
    refine ⟨toLex (t,(ofLex q).2),⟨ht,?_⟩,?_⟩
    · change (ofLex q).2 < weight (E μ) t
      rw [← h.return_weight hm.symm,he]
      exact hq.2
    · change toLex (α μ t,(ofLex q).2) = q
      rw [he]
      rfl

theorem mark_count (μ : Model) :
    (marks (Δ μ) (twoHits μ)).encard = (marks (E μ) {t | live μ t}).encard := by
  rw [← mark_image]
  apply InjOn.encard_image
  intro p hp q hq he
  have hx : α μ (ofLex p).1 = α μ (ofLex q).1 :=
    congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).1) he
  have hy := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) he
  change (ofLex p).2 = (ofLex q).2 at hy
  exact congrArg toLex (Prod.ext ((α_strict μ).injOn hp.1 hq.1 hx) hy)

theorem live.return_order (h : live μ t) (he : α μ t = β μ t)
    (hb : (marks (E μ) {s | live μ s}).encard ≤ 3) :
    analyticOrderAt (Δ μ) (α μ t) = analyticOrderAt (axisGap μ) t := by
  have hret : α μ t ∈ twoHits μ := ⟨h.start,by rw [h.next,← he]; exact h.start⟩
  have hb' := (mark_count μ).le.trans hb
  rw [order_weight (return_analytic hret) hret hb',h.return_weight he,
    ← order_weight h.energy_analytic h hb]
  exact AnalyticFlow.energy_height_order h

theorem order_count (hb : (marks (E μ) {s | live μ s}).encard ≤ 3) :
    (orders (Δ μ) (twoHits μ)).encard = (marks (E μ) {s | live μ s}).encard := by
  rw [orders_eq_marks (fun _ h => return_analytic h) ((mark_count μ).le.trans hb),mark_count]

end Rotor.OddOrbit
end
