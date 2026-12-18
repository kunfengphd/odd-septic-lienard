import TaylorBounds

/-! Locate each event strictly between the two predicted endpoint
samples, then enclose the other coordinate at that unknown time. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor
open Fast
variable {s : Summary} {rs : List ℕ} {j : ℕ} {x v : ℝ → ℝ} {a b : ℝ}

theorem sample {p P : Table} {d : I} {δ : ℝ}
    (hk : AtStep s.m (row rs j) p P) (en : Enclosed s rs x v)
    (tr : Trace s rs) (hj : j < s.count) (hδ : δ ∈ Icc (0:ℝ) (1/64)) (hd : d.covers δ) :
    (horner p.p d 14 (row rs j).rx).covers (x (cut j + δ)) ∧
    (horner p.q d 14 (row rs j).rv).covers (v (cut j + δ)) := by
  have h := en.cover _ hj
  exact window (x := fun u => x (cut j + u)) (v := fun u => v (cut j + u)) (δ := δ)
    (tr.tube _ hj) (arc_shift (s := s) en.ode hj)
    (by simpa only [add_zero] using h.x0) (by simpa only [add_zero] using h.v0)
    hk.h hk.H' hk.rx hk.rv hδ hd

theorem Refines.precise (h : Refines s rs) (hc : Fast.check s rs = true)
    (en : Enclosed s rs x v) (ev : Events s x v a b) :
    s.axisTime.covers a ∧ s.axisVel.covers (-v a) ∧ s.stopTime.covers b ∧
    s.stopRad.covers (-x b) := by
  obtain ⟨p,P,q,Q,hp,hq,hx,hx',hv,hv₁,hv₂,hy⟩ := h
  have tr := trace hc
  have hj := tr.axisIndex.2
  have hl : s.last + 1 = s.count := by unfold Summary.last; omega
  have ha : s.axle < s.count := by omega
  have hb : s.last < s.count := by omega
  obtain ⟨hw,hz⟩ := within hc
  obtain ⟨hm,hn⟩ := cell_directions en tr ev
  have hma : a ∈ cell s.axle := Ioo_subset_Icc_self ev.axis
  have hmb : b ∈ cell s.last := ⟨ev.turn.1.le,by rw [hl]; exact ev.turn.2.le⟩
  have hxl := (sample hp en tr ha hw.left (point_ticks _)).1.pos hx
  have hxr := (sample hp en tr ha hw.right (point_ticks _)).1.neg hx'
  have hvl := (sample hq en tr hb hz.left (point_ticks _)).2.neg hv₁
  have hvr := (sample hq en tr hb hz.right (point_ticks _)).2.pos hv₂
  have ha' : (s.window s.axisTime s.axle).covers (a - cut s.axle) := by
    apply bound_time
    · exact le_of_not_gt (fun ht =>
        hxl.not_ge ((hm.antitoneOn hma (local_cell hw.left) ht.le).trans_eq ev.hit.1))
    · exact le_of_not_gt (fun ht =>
        hxr.not_ge (ev.hit.1.symm.trans_le (hm.antitoneOn (local_cell hw.right) hma ht.le)))
  have hb' : (s.window s.stopTime s.last).covers (b - cut s.last) := by
    apply bound_time
    · exact le_of_not_gt (fun ht =>
        hvl.not_ge (ev.stop.1.symm.trans_le (hn.monotoneOn hmb (local_cell hz.left) ht.le)))
    · exact le_of_not_gt (fun ht =>
        hvr.not_ge ((hn.monotoneOn (local_cell hz.right) hmb ht.le).trans_eq ev.stop.1))
  have hv' := (sample hp en tr ha (cell_local hma) ha').2
  have hy' := (sample hq en tr hb (cell_local hmb) hb').1
  rw [hv,add_sub_cancel] at hv'
  rw [hy,add_sub_cancel] at hy'
  exact ⟨absolute ha',reflect hv',absolute hb',reflect hy'⟩

theorem Refines.events (h : Refines s rs) (ht : Steps s rs) (hc : Fast.check s rs = true)
    (sol : Arc x v s.m.accel (cut s.count)) (hx : x 0 = (s.src.natAbs:ℝ)/E8) (hv : v 0 = 0) :
    ∃ a b, Events s x v a b ∧ s.axisVel.covers (-v a) ∧ s.stopRad.covers (-x b) := by
  have en := ht.enclosed hc sol hx hv
  obtain ⟨a,b,ev⟩ := en.events (trace hc)
  have hh := h.precise hc en ev
  exact ⟨a,b,ev,hh.2.1,hh.2.2.2⟩

end Rotor.Cert.Taylor
