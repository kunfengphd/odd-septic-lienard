import JoinGraph
import CaptureTheorem
import CertEvents

/-! The sign-reversed flight moves to the right. Its chart is regular
for squared speed at the initial and terminal stops. -/
open Set Filter
noncomputable section
namespace Rotor.Join
open Trap Cert

def nominal (m : Model) : ℝ := if m == .smallB then 12 else 10.954931640625
def delta (m : Model) : ℝ := (m.sign:ℝ)/100
def input (m : Model) : ℝ := -((m.sign:ℝ)*7/1000)
def start (s : Summary) : ℝ := -((s.src.natAbs:ℝ)/E8)

structure Flight (s : Summary) (P : ℝ → ℝ) (r : ℝ) : Prop where
  graph : Profile (corner (nominal s.m) (delta s.m)) P (input s.m) (start s) r
  initial : P (start s) = 0
  stop : P r = 0
  pos : ∀ y ∈ Ioo (start s) r, 0 < P y
  speed : ∀ y ∈ Icc (start s) r, P y < 3
  axis : s.axisVel.covers (P 0)
  radius : s.stopRad.covers r

variable {s : Summary} {x v : ℝ → ℝ} {a b : ℝ}

theorem accel_eq (m : Model) (y p : ℝ) :
    -m.accel y p = -(-y) - corner (nominal m) (delta m) (-y)*(-p)+input m := by
  unfold Model.accel Enclosure.accel corner damp nominal delta input
  ring

theorem flight (sol : Enclosure.Arc x v s.m.accel (cut s.count))
    (hx : x 0 = (s.src.natAbs:ℝ)/E8) (hv : v 0 = 0) (e : Events s x v a b)
    (ea : s.axisVel.covers (-v a)) (eb : s.stopRad.covers (-x b)) :
    ∃ P r, Flight s P r := by
  have hb := e.time.1.trans e.time.2
  have hx' : ContinuousOn (-x) (Icc 0 b) := (sol.cx.mono (Icc_subset_Icc_right e.turn.2.le)).neg
  have hv' : ContinuousOn (-v) (Icc 0 b) := (sol.cv.mono (Icc_subset_Icc_right e.turn.2.le)).neg
  have dx (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (-x) ((-v) t) t :=
    (sol.dx t ⟨ht.1,ht.2.trans e.turn.2⟩).neg
  have dv (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (-v)
      (-(-x) t-corner (nominal s.m) (delta s.m) ((-x) t)*(-v) t+input s.m) t := by
    simp only [Pi.neg_apply,← accel_eq]
    exact (sol.dv t ⟨ht.1,ht.2.trans e.turn.2⟩).neg
  have hm : StrictMonoOn (-x) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hx'
    rw [interior_Icc]
    intro t ht
    rw [(dx t ht).deriv]
    exact neg_pos.mpr (e.first t ht)
  obtain ⟨P,hP,hP'⟩ := lift_graph hb hx' hv' hm
  have hn (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ (-v) t := by
    rcases ht.1.eq_or_lt with hh|hh
    · simp [← hh,hv]
    rcases ht.2.eq_or_lt with h'|h'
    · simp [h',e.stop.1]
    exact (neg_pos.mpr (e.first t ⟨hh,h'⟩)).le
  have h0 : start s = (-x) 0 := by simp [start,hx]
  refine ⟨P,(-x) b,?_,?_,?_,?_,?_,?_,eb⟩
  · rw [h0]
    exact square hb hx' hv' hm dx dv (by unfold corner damp; fun_prop) hP hP' hn
  · rw [h0,hP' 0 (left_mem_Icc.mpr hb.le)]
    simp [hv]
  · rw [hP' b (right_mem_Icc.mpr hb.le)]
    simp [e.stop.1]
  · rw [h0]
    intro y hy
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hb.le hx' (Ioo_subset_Icc_self hy)
    rw [hP' t ht]
    exact neg_pos.mpr (e.first t ⟨ht.1.lt_of_ne fun e' => hy.1.ne (by rw [e']),
      ht.2.lt_of_ne fun e' => hy.2.ne (by rw [e'])⟩)
  · rw [h0]
    intro y hy
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hb.le hx' hy
    rw [hP' t ht]
    exact (neg_le_abs _).trans_lt (e.speed t ht)
  · have hu := hP' a ⟨e.time.1.le,e.time.2.le⟩
    simp only [Pi.neg_apply,e.hit.1,neg_zero] at hu
    rw [hu]
    exact ea

end Rotor.Join
end
