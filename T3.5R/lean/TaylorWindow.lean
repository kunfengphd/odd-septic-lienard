import TaylorJet

/-! A window may be the whole cell, the terminal point, or a narrower
event bracket. The Taylor remainders can sample two different times. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor

variable {x v : ℝ → ℝ} {m : Model} {r : Record} {t T : Table} {δ : ℝ} {d : I}

theorem horner_ok {p : ℕ → I} {q : ℕ → ℝ} {R : I} {z : ℝ} (hd : d.covers δ)
    (n : ℕ) (hp : ∀ i ≤ n, (p i).covers (q i)) (hz : R.covers z) :
    (horner p d n R).covers (Expr.horner q δ n z) := by
  induction n generalizing R z with
  | zero => exact (hp 0 le_rfl).add (hd.mul hz)
  | succ n ih =>
    exact ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      ((hp _ le_rfl).add (hd.mul hz))

theorem polynomial {A : Expr} {p : ℕ → I} {R : I} {n : ℕ}
    (sol : Arc x v A.eval (1/64)) (e : Expr)
    (hq : ∀ i ≤ n, (p i).covers ((Expr.jet A e i).eval (x 0) (v 0)))
    (hr : ∀ u ∈ Icc (0:ℝ) (1/64), R.covers ((Expr.jet A e (n+1)).eval (x u) (v u)))
    (hδ : δ ∈ Icc 0 (1/64 : ℝ)) (hd : d.covers δ) :
    (horner p d n R).covers (e.eval (x δ) (v δ)) := by
  obtain ⟨s,hs,he⟩ := Expr.horner_step sol e n hδ
  rw [he]
  exact horner_ok hd n hq (hr s ⟨hs.1,hs.2.trans hδ.2⟩)

theorem window (hg : Fast.Guard m r) (sol : Arc x v m.accel (1/64))
    (hx : r.x.covers (x 0)) (hv : r.v.covers (v 0))
    (ht : Recurrence m r.x r.v 14 t) (hT : Recurrence m r.X r.V 15 T)
    (hr : T.p 15 = r.rx) (hs : T.q 15 = r.rv)
    (hδ : δ ∈ Icc 0 (1/64 : ℝ)) (hd : d.covers δ) :
    (horner t.p d 14 r.rx).covers (x δ) ∧ (horner t.q d 14 r.rv).covers (v δ) := by
  have tube := actual_tube hg sol hx hv
  have sol' : Arc x v (expr m).eval (1/64) := by rw [expr_eval]; exact sol
  have hq := ht.sound hx hv
  have hR (u : ℝ) (hu : u ∈ Icc 0 (1/64 : ℝ)) :=
    hT.sound (tube u hu).1 (tube u hu).2 15 le_rfl
  rw [← hr,← hs]
  exact ⟨polynomial (p := t.p) (R := T.p 15) (n := 14) sol' .pos
    (fun i hi => (hq i hi).1) (fun u hu => (hR u hu).1) hδ hd,
    polynomial (p := t.q) (R := T.q 15) (n := 14) sol' .vel
    (fun i hi => (hq i hi).2) (fun u hu => (hR u hu).2) hδ hd⟩

theorem Step.local (h : Step m r) (hg : Fast.Guard m r) (sol : Arc x v m.accel (1/64))
    (hx : r.x.covers (x 0)) (hv : r.v.covers (v 0)) :
    r.x1.covers (x (1/64)) ∧ r.v1.covers (v (1/64)) ∧
    ∀ u ∈ Icc (0:ℝ) (1/64), r.xt.covers (x u) ∧ r.vt.covers (v u) := by
  obtain ⟨p,q,hp,hq,hr,hs,h1,h2,h3,h4⟩ := h
  have hH : (point H).covers (1/64) := by
    simp only [I.covers,I.toBox,Box.Has,Box.raw,point]
    norm_num [H,S]
  have hb : (1/64:ℝ) ∈ Icc 0 (1/64:ℝ) := ⟨by norm_num,le_rfl⟩
  have last := window hg sol hx hv hp hq hr hs hb hH
  rw [← h1,← h2,← h3,← h4]
  exact ⟨last.1,last.2,fun _ hu => window hg sol hx hv hp hq hr hs hu (unit_time hu)⟩

end Rotor.Cert.Taylor
