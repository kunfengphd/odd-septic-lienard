import BasinEntry

/-! A signed graph of the right boundary of a periodic orbit.
The negative extension beyond the poles avoids any extra boundary on
the ordinate axis. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

structure Barrier (μ : Model) (p : ℝ) (Γ : Set (ℝ × ℝ)) (g : ℝ → ℝ) : Prop where
  radius : 0 < p
  orbit : Orbit μ Γ
  top : (0,p) ∈ Γ
  symmetric : ∀ x y : ℝ, (x,y) ∈ Γ ↔ (-x,-y) ∈ Γ
  cont : Continuous g
  graph : ∀ x ≥ 0, ∀ y : ℝ, (x,y) ∈ Γ ↔ x^2/2 = g y
  inside : ∀ y : ℝ, 0 < g y ↔ |y| < p
  outside : ∀ y : ℝ, g y < 0 ↔ p < |y|
  zero : ∀ y : ℝ, g y = 0 ↔ |y| = p

variable {μ : Model} {p : ℝ} {f : ℝ → ℝ}

def rim (p : ℝ) (f : ℝ → ℝ) (y : ℝ) := f (max (-p) (min p y)) + min 0 (p-|y|)

theorem rim_cont (h : ClosedGraph μ f (-p) p) : Continuous (rim p f) := by
  have h₁ : Continuous (fun y : ℝ => max (-p) (min p y)) := by fun_prop
  have h₂ : Continuous (fun y : ℝ => f (max (-p) (min p y))) :=
    h.cont.comp_continuous h₁ (fun y => ⟨le_max_left _ _,max_le h.ordered.le (min_le_left _ _)⟩)
  exact h₂.add (by fun_prop)

theorem rim_core (f : ℝ → ℝ) {y : ℝ} (hy : |y| ≤ p) : rim p f y = f y := by
  have hx := abs_le.mp hy
  rw [rim,min_eq_right hx.2,max_eq_right hx.1,min_eq_left (sub_nonneg.mpr hy),add_zero]

theorem rim_sign (h : ClosedGraph μ f (-p) p) (y : ℝ) :
    (0 < rim p f y ↔ |y| < p) ∧ (rim p f y < 0 ↔ p < |y|) ∧ (rim p f y = 0 ↔ |y| = p) := by
  rcases lt_trichotomy |y| p with hl | he | hr
  · rw [rim_core f hl.le]
    have hp := (h.interior y (abs_lt.mp hl)).1
    exact ⟨iff_of_true hp hl,iff_of_false hp.not_gt hl.not_gt,iff_of_false hp.ne' hl.ne⟩
  · have hz : rim p f y = 0 := by
      rw [rim_core f he.le]
      rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy] at he
        rw [he,h.upper]
      · rw [abs_of_nonpos hy] at he
        rw [show y = -p by linarith,h.lower]
    simp [hz,he]
  have hn : rim p f y < 0 := by
    rw [rim,min_eq_right (sub_nonpos.mpr hr.le)]
    rcases lt_abs.mp hr with hy|hy
    · rw [min_eq_left hy.le,max_eq_right h.ordered.le,h.upper,zero_add]
      exact sub_neg.mpr hr
    · have h₁ : y < -p := by linarith
      rw [max_eq_left ((min_le_right p y).trans h₁.le),h.lower,zero_add]
      exact sub_neg.mpr hr
  exact ⟨iff_of_false hn.not_gt hr.not_gt,iff_of_true hn hr,iff_of_false hn.ne hr.ne'⟩

end Rotor.DGlobal
