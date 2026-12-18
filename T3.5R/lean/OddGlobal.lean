import OddRootsCount
import OddSection

/-! Full analytical counting on the positive section, with no input
about trajectories, existence domains, signs of integrals or maps.
The head of the coefficient list is the highest nonzero term of R. -/
open Set T35.SchwarzGlobal Rotor.AnalyticFlow
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

def cap (c : ℝ) : ℕ∞ := if c < 0 then 3 else 2

theorem cap_le (c : ℝ) : cap c ≤ 3 := by
  unfold cap
  split <;> norm_num

def Admissible (μ : Model) : Prop := OddRoots.High μ.tail ∧ OddRoots.poly μ.tail ≠ 0

theorem admissible_cons {μ : Model} {N : ℕ} {d : ℝ} {l : Tail}
    (ht : μ.tail = (N,d)::l) (hN : 3 ≤ N) (hd : d ≠ 0)
    (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N) : Admissible μ := by
  unfold Admissible
  rw [ht]
  refine ⟨?_,OddRoots.leading_witness hd (fun jd hj => (hl jd hj).2)⟩
  intro jd hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hN
  · exact (hl jd hj).1

variable {μ : Model} {t : ℝ}

theorem Admissible.energy_bound (h : Admissible μ) :
    (marks (E μ) {s | live μ s}).encard ≤ cap μ.c := by
  unfold cap
  split
  · exact negative_bound h.1 h.2 ‹μ.c < 0›
  · exact nonnegative_bound h.1 h.2 (le_of_not_gt ‹¬ μ.c < 0›)

theorem Admissible.peak_count (h : Admissible μ) :
    (orders (axisGap μ) {s | live μ s}).encard ≤ cap μ.c := by
  have he : orders (axisGap μ) {s | live μ s} = orders (E μ) {s | live μ s} := by
    ext p
    apply and_congr_right
    intro ht
    exact iff_of_eq (congrArg (fun v : ℕ∞ => ((ofLex p).2 : ℕ∞) < v)
      (AnalyticFlow.energy_height_order (show (knobs μ,(ofLex p).1) ∈ domain μ.tail from ht)).symm)
  rw [he,orders_eq_marks (I := {s | live μ s}) (fun _ hp => live.energy_analytic hp)
    (h.energy_bound.trans (cap_le _))]
  exact h.energy_bound

theorem Admissible.return_count (h : Admissible μ) :
    (orders (Δ μ) (twoHits μ)).encard ≤ cap μ.c := by
  rw [order_count (h.energy_bound.trans (cap_le _))]
  exact h.energy_bound

theorem Admissible.order_at_cycle (h : Admissible μ) (hp : live μ t)
    (hz : axisGap μ t = 0) :
    analyticOrderAt (Δ μ) (α μ t) = analyticOrderAt (axisGap μ) t :=
  hp.return_order (hp.zero.mp ((AnalyticFlow.energy_zero_iff hp).mpr hz))
    (h.energy_bound.trans (cap_le _))

theorem global_return {l : Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε) (hs : ∀ z > 0, 0 ≤ OddJet.P₃ ((N,d)::l) z) (a b c : ℝ) :
    let m : Model := ⟨(N,d)::l,ε,a,b,c,hε,hs⟩
    (orders (Δ m) (twoHits m)).encard ≤ cap c := by
  let m : Model := ⟨(N,d)::l,ε,a,b,c,hε,hs⟩
  exact (admissible_cons (μ := m) rfl hN hd hl).return_count

/-- In this example T''' vanishes inside the positive axis and the
coefficients have mixed signs. Both cases of the bound are covered. -/
theorem degree_eleven {ε : ℝ} (hε : 0 < ε) (a b c : ℝ) :
    let m : Model := ⟨OddJet.exampleTail,ε,a,b,c,hε,fun z _ => by
      rw [OddJet.mixed_third]; positivity⟩
    (orders (Δ m) (twoHits m)).encard ≤ cap c := by
  apply global_return (l := [(4,-5/9),(3,10/7)]) (N := 5) (d := 1/11)
    (by decide) (by norm_num) _ hε (fun z _ => by
      change 0 ≤ OddJet.P₃ OddJet.exampleTail z
      rw [OddJet.mixed_third]
      positivity) a b c
  simp

end Rotor.OddOrbit
end
