import TaylorEvents
import TaylorRefineSpec

/-! Convert a checked absolute integer window to cell-local time and
back. All comparisons are exact inequalities over the reals. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor
open Fast
variable {s : Summary} {rs : List ℕ} {j : ℕ} {x v : ℝ → ℝ} {a b : ℝ}

def ticks (z : ℤ) : ℝ := (z : ℝ)/S

theorem ticks_exact (z : ℤ) : ticks z * S = z := div_mul_cancel₀ _ Spos'.ne'

theorem point_ticks (z : ℤ) : (point z).covers (ticks z) := by
  simp only [I.covers,I.toBox,Box.Has,Box.raw,point,ticks_exact,le_refl,and_self]

theorem ticks_in {z : ℤ} (hl : 0 ≤ z) (hr : z ≤ H) :
    ticks z ∈ Icc (0:ℝ) (1/64) := by
  constructor
  · exact div_nonneg (by exact_mod_cast hl) Spos'.le
  · rw [ticks,div_le_iff₀ Spos']
    have he : (H:ℝ) = (1/64:ℝ)*S := by norm_num [S,H]
    exact (show (z:ℝ) ≤ H by exact_mod_cast hr).trans_eq he

def WithinStep (i : I) : Prop := 0 ≤ i.lo ∧ i.lo ≤ i.hi ∧ i.hi ≤ H

theorem within (hc : check s rs = true) :
    WithinStep (s.window s.axisTime s.axle) ∧ WithinStep (s.window s.stopTime s.last) := by
  have hm := ((Bool.and_eq_true _ _).mp hc).1
  have hi := (trace hc).axisIndex
  simp only [Summary.meta,Bool.and_eq_true,decide_eq_true_eq] at hm
  simp only [WithinStep,Summary.window,Summary.last,sub,point,H] at *
  omega

theorem WithinStep.left {i : I} (h : WithinStep i) : ticks i.lo ∈ Icc (0:ℝ) (1/64) :=
  ticks_in h.1 (h.2.1.trans h.2.2)

theorem WithinStep.right {i : I} (h : WithinStep i) : ticks i.hi ∈ Icc (0:ℝ) (1/64) :=
  ticks_in (h.1.trans h.2.1) h.2.2

theorem cell_local (ha : a ∈ cell j) : a - cut j ∈ Icc (0:ℝ) (1/64) := by
  rw [cell,cut_succ] at ha
  exact ⟨sub_nonneg.mpr ha.1,by linarith [ha.2]⟩

theorem local_cell (ha : a ∈ Icc (0:ℝ) (1/64)) : cut j + a ∈ cell j := by
  rw [cell,cut_succ]
  exact ⟨le_add_of_nonneg_right ha.1,add_le_add_right ha.2 _⟩

theorem bound_time {i : I} (hl : cut j + ticks i.lo ≤ a) (hr : a ≤ cut j + ticks i.hi) :
    i.covers (a - cut j) := by
  have h₁ : ticks i.lo ≤ a - cut j := by linarith
  have h₂ : a - cut j ≤ ticks i.hi := by linarith
  exact ⟨(ticks_exact _).symm.trans_le (mul_le_mul_of_nonneg_right h₁ Spos'.le),
    (mul_le_mul_of_nonneg_right h₂ Spos'.le).trans_eq (ticks_exact _)⟩

theorem absolute {i : I} (h : (s.window i j).covers (a - cut j)) : i.covers a := by
  have he : cut j * S = ((j:Int):ℝ)*H := by
    rw [cut,Int.cast_natCast]
    have hh : (H:ℝ) = (1/64:ℝ)*S := by norm_num [S,H]
    rw [hh]
    ring
  simp only [I.covers,I.toBox,Box.Has,Box.raw,Summary.window,sub,point,Int.cast_sub,
    Int.cast_mul,sub_mul,he] at h
  exact ⟨(sub_le_sub_iff_right _).mp h.1,(sub_le_sub_iff_right _).mp h.2⟩

theorem reflect {i : I} (h : (reflected i).covers a) : i.covers (-a) := by
  simp only [I.covers,I.toBox,Box.Has,Box.raw,reflected,Int.cast_neg,neg_mul] at *
  exact ⟨le_neg.mpr h.2,neg_le.mpr h.1⟩

theorem cell_directions (en : Enclosed s rs x v) (tr : Trace s rs) (ev : Events s x v a b) :
    StrictAntiOn x (cell s.axle) ∧ StrictMonoOn v (cell s.last) := by
  obtain ⟨hi,hj⟩ := tr.axisIndex
  have hl : s.last + 1 = s.count := by unfold Summary.last; omega
  have ha : s.axle < s.count := by omega
  have ht : s.last < s.count := by omega
  have ho : s.axle < s.last := by omega
  have hm := ((tr.turns _ ht).final (hi.trans ho) hl).2.2
  refine ⟨?_,en.inc tr ht hm⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (en.ode.cx.mono (sub_cell ha))
  rw [interior_Icc]
  intro t hw
  rw [(en.ode.dx t (sub_interior ha hw)).deriv]
  exact ev.first _ ⟨(cut_pos _ hi).trans hw.1,
    hw.2.trans ((cut_strict.monotone ho).trans_lt ev.turn.1)⟩

end Rotor.Cert.Taylor
