import EndExtraOrder

/-! The shooting lemma including the parameter region where one
of the two half-orbits need not hit the axis in finite time. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit

variable {μ : Model} {t : ℝ}

def inA (μ : Model) (t a : ℝ) := extended μ.tail ((μ.ε,a,μ.b,μ.c),t)
def inB (μ : Model) (t b : ℝ) := extended μ.tail ((μ.ε,μ.a,b,μ.c),t)
def inC (μ : Model) (t c : ℝ) := extended μ.tail ((μ.ε,μ.a,μ.b,c),t)

theorem section_a (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    (0 ≤ μ.c → StrictMono (inA μ t)) ∧ (live μ t → 0 < deriv (inA μ t) μ.a) := by
  let M := {μ with a := 0}
  let e : ShapeStep := (1,0,0)
  have hb : ∀ x > 0, 0 < bump M e x := by
    intro x hx
    simpa [bump,e,M] using mul_pos μ.positive (pow_pos hx 5)
  have hg : inA μ t = gap M e t := by
    funext a
    simp only [inA,gap,coord,along,knobs,M,e,mul_one,mul_zero,zero_add,add_zero]
  rw [hg]
  constructor
  · intro hc p q hpq
    exact gap_strict (μ := M) hl ht hb hpq (fun r _ => by simpa [along,M,e] using hc)
  intro h
  exact gap_deriv ht hb (by simpa [along,M,e] using h)

theorem section_b (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    (0 ≤ μ.c → StrictMono (inB μ t)) ∧ (live μ t → 0 < deriv (inB μ t) μ.b) := by
  let M := {μ with b := 0}
  let e : ShapeStep := (0,1,0)
  have hb : ∀ x > 0, 0 < bump M e x := by
    intro x hx
    simpa [bump,e,M] using mul_pos μ.positive (pow_pos hx 3)
  have hg : inB μ t = gap M e t := by
    funext b
    simp only [inB,gap,coord,along,knobs,M,e,mul_one,mul_zero,zero_add,add_zero]
  rw [hg]
  constructor
  · intro hc p q hpq
    exact gap_strict (μ := M) hl ht hb hpq (fun r _ => by simpa [along,M,e] using hc)
  intro h
  exact gap_deriv ht hb (by simpa [along,M,e] using h)

theorem section_c (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    StrictMonoOn (inC μ t) (Ici 0) ∧ (live μ t → 0 < deriv (inC μ t) μ.c) := by
  let M := {μ with c := 0}
  let e : ShapeStep := (0,0,1)
  have hb : ∀ x > 0, 0 < bump M e x := by
    intro x hx
    simpa [bump,e,M] using mul_pos μ.positive hx
  have hg : inC μ t = gap M e t := by
    funext c
    simp only [inC,gap,coord,along,knobs,M,e,mul_one,mul_zero,zero_add,add_zero]
  rw [hg]
  constructor
  · intro p hp q _ hpq
    exact gap_strict (μ := M) hl ht hb hpq (fun r hr => by
      simpa [along,M,e] using (show 0 ≤ p from hp).trans hr.1)
  intro h
  exact gap_deriv ht hb (by simpa [along,M,e] using h)

/-- Joint continuity in the peak height and in all four real parameters,
agreement with the physical energy gap and analyticity at each regular height,
regularity of every zero, strict coefficient monotonicity for c nonnegative,
and strict positivity of all three partials on the whole two-hit domain. -/
theorem shooting (hl : OddRoots.High μ.tail) (ht : 0 < t) :
    ContinuousAt (extended μ.tail) (knobs μ,t) ∧
    (live μ t → AnalyticAt ℝ (extended μ.tail) (knobs μ,t) ∧
      extended μ.tail (knobs μ,t) = E μ t) ∧
    (extended μ.tail (knobs μ,t) = 0 ↔ live μ t ∧ E μ t = 0) ∧
    (0 ≤ μ.c → StrictMono (inA μ t) ∧ StrictMono (inB μ t)) ∧
    StrictMonoOn (inC μ t) (Ici 0) ∧
    (live μ t → 0 < deriv (inA μ t) μ.a ∧ 0 < deriv (inB μ t) μ.b ∧
      0 < deriv (inC μ t) μ.c) := by
  obtain ⟨hc,ha,hz⟩ := shooting_continuity (μ := μ) hl ht
  obtain ⟨ma,da⟩ := section_a (μ := μ) hl ht
  obtain ⟨mb,db⟩ := section_b (μ := μ) hl ht
  obtain ⟨mc,dc⟩ := section_c (μ := μ) hl ht
  exact ⟨hc,ha,hz,fun hp => ⟨ma hp,mb hp⟩,mc,fun h => ⟨da h,db h,dc h⟩⟩

end Rotor.EndTrace
end
