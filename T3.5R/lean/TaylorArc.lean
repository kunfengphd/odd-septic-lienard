import TaylorWindow
import CertEvents

/-! Shift a true solution to each ledger cell, then propagate the two
initial enclosures by induction. No relation between Taylor polynomials
from distinct cells is required. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor
open Fast
variable {x v : ℝ → ℝ} {s : Summary} {rs : List ℕ} {j : ℕ} {r : Record}

theorem cut_succ (j : ℕ) : cut (j+1) = cut j + 1/64 := by
  simp only [cut,Nat.cast_add,Nat.cast_one,add_div]

theorem arc_shift (sol : Arc x v s.m.accel (cut s.count)) (hj : j < s.count) :
    Arc (fun u => x (cut j + u)) (fun u => v (cut j + u)) s.m.accel (1/64) := by
  have hm : MapsTo (fun u => cut j + u) (Icc (0:ℝ) (1/64)) (Icc 0 (cut s.count)) := by
    intro u hu
    apply sub_cell hj
    rw [cell,cut_succ]
    exact ⟨le_add_of_nonneg_right hu.1,add_le_add_right hu.2 _⟩
  have hi (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (1/64)) : cut j + u ∈ Ioo 0 (cut s.count) := by
    apply sub_interior hj
    rw [cut_succ]
    exact ⟨lt_add_of_pos_right _ hu.1,add_lt_add_right hu.2 _⟩
  have hc : ContinuousOn (fun u : ℝ => cut j + u) (Icc 0 (1/64)) :=
    (continuous_const.add continuous_id).continuousOn
  refine ⟨sol.cx.comp hc hm,sol.cv.comp hc hm,?_,?_⟩
  · intro u hu
    simpa only [Function.comp_def,mul_one] using
      (sol.dx _ (hi u hu)).comp u ((hasDerivAt_id' u).const_add (cut j))
  · intro u hu
    simpa only [Function.comp_def,mul_one] using
      (sol.dv _ (hi u hu)).comp u ((hasDerivAt_id' u).const_add (cut j))

theorem Step.cell (h : Step s.m r) (hg : Guard s.m r)
    (sol : Arc x v s.m.accel (cut s.count)) (hj : j < s.count)
    (hx : r.x.covers (x (cut j))) (hv : r.v.covers (v (cut j))) : Covered r j x v := by
  have loc := h.local hg (arc_shift (s := s) sol hj)
    (by simpa only [add_zero] using hx) (by simpa only [add_zero] using hv)
  refine ⟨hx,hv,?_,?_,?_⟩
  · rw [cut_succ]
    exact loc.1
  · rw [cut_succ]
    exact loc.2.1
  intro u hu
  rw [Cert.cell,cut_succ] at hu
  have hm : u - cut j ∈ Icc (0:ℝ) (1/64) := ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
  simpa only [add_sub_cancel] using loc.2.2 _ hm

def Steps (s : Summary) (rs : List ℕ) : Prop := ∀ j < s.count, Step s.m (row rs j)

theorem propagate (h : Steps s rs) (tr : Trace s rs) (sol : Arc x v s.m.accel (cut s.count))
    (hx : (row rs 0).x.covers (x 0)) (hv : (row rs 0).v.covers (v 0)) :
    ∀ i < s.count, Covered (row rs i) i x v := by
  intro i
  induction i with
  | zero =>
    intro hi
    apply (h _ hi).cell (tr.tube _ hi) sol hi
    · rwa [cut_zero]
    · rwa [cut_zero]
  | succ i ih =>
    intro hi
    have last := ih (Nat.lt_of_succ_lt hi)
    have link := tr.links _ hi (Nat.zero_lt_succ _)
    apply (h _ hi).cell (tr.tube _ hi) sol hi
    · rw [← link.1]
      exact last.x1
    · rw [← link.2]
      exact last.v1

end Rotor.Cert.Taylor
