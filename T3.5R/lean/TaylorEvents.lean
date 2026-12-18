import TaylorArc

/-! The launch state is the recorded signed grid radius reflected to the
positive axis, with zero velocity. It is derived from the checked chain. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor
open Fast
variable {s : Summary} {rs : List ℕ} {x v : ℝ → ℝ}

theorem box_start {a : ℤ} (hl : 0 ≤ a) (hu : a < 3*E8) :
    Encodes (enc (box a E8)) (box a E8) := by
  apply enc_ok
  simp only [box,div,point,S,E8] at *
  omega

theorem starts_eq {a : I} {n i : ℕ} (ha : Encodes (enc a) a)
    (he : Fast.eq (enc a) (interval n i) = true) : a = pair n i := by
  rw [← ha.eq,← raw_eq]
  simp only [Fast.eq,Nat.beq_eq,Bool.and_eq_true] at he
  rw [decode,decode,he.1,he.2]
  rfl

theorem launch (hc : check s rs = true) :
    (row rs 0).x = s.start ∧ (row rs 0).v = zero := by
  have htr := trace hc
  have hh : 0 < rs.length := by
    rw [htr.count]
    exact htr.axisIndex.1.trans ((Nat.lt_succ_self s.axle).trans htr.axisIndex.2)
  obtain ⟨hm,h⟩ := (Bool.and_eq_true _ _).mp hc
  have h₀ := (get_chain h 0 hh).2
  simp only [Summary.meta,Bool.and_eq_true,decide_eq_true_eq] at hm
  have hs : (s.src.natAbs:ℤ) < 3*E8 := by omega
  have ht : Encodes (enc s.start) s.start := box_start (Int.natCast_nonneg _) hs
  rw [row,getElem!_pos rs 0 hh]
  exact ⟨(starts_eq (n := rs[0]) (i := 0) ht h₀.1).symm,
    (starts_eq (n := rs[0]) (i := 1) (enc_ok zero (by decide +kernel)) h₀.2).symm⟩

theorem Steps.enclosed (h : Steps s rs) (hc : check s rs = true)
    (sol : Arc x v s.m.accel (cut s.count))
    (hx : x 0 = (s.src.natAbs:ℝ)/E8) (hv : v 0 = 0) : Enclosed s rs x v := by
  have hl := launch hc
  refine ⟨sol,hv,propagate h (trace hc) sol ?_ ?_⟩
  · rw [hl.1,hx]
    simpa only [Summary.start,Int.cast_natCast] using
      (rational (a := s.src.natAbs) (d := E8) (by decide +kernel))
  · rw [hl.2,hv]
    simp [I.covers,I.toBox,Box.Has,Box.raw,zero,point]

theorem Steps.events (h : Steps s rs) (hc : check s rs = true)
    (sol : Arc x v s.m.accel (cut s.count))
    (hx : x 0 = (s.src.natAbs:ℝ)/E8) (hv : v 0 = 0) :
    ∃ a b, Events s x v a b :=
  (h.enclosed hc sol hx hv).events (trace hc)

theorem trajectory_events (a : Summary × List ℕ) (ha : a ∈ Log.records)
    (h : Steps a.1 a.2) (sol : Arc x v a.1.m.accel (cut a.1.count))
    (hx : x 0 = (a.1.src.natAbs:ℝ)/E8) (hv : v 0 = 0) :
    ∃ u w, Events a.1 x v u w :=
  h.events (Log.all_checked.2.2 _ ha) sol hx hv

end Rotor.Cert.Taylor
