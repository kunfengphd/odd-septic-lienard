import CertFacts
import EnclosureSeries

/-! From checked signed integers to the real field and its Picard tube. -/
open Set
noncomputable section
namespace Rotor.Cert
open Rotor.Enclosure

def I.toBox (b : I) : Box := ⟨b.lo,b.hi⟩
def I.covers (b : I) (x : ℝ) := b.toBox.Has S x

theorem Spos : 0 < S := by decide +kernel
theorem Spos' : 0 < (S:ℝ) := by exact_mod_cast Spos

theorem rational {a d : Int} (hd : 0 < d) : (box a d).covers ((a:ℝ)/d) :=
  Box.rational_ok S a hd

variable {a b : I} {x y : ℝ}

theorem I.covers.add (hx : a.covers x) (hy : b.covers y) :
    (Cert.add a b).covers (x+y) := Box.add_ok hx hy

theorem I.covers.sub (hx : a.covers x) (hy : b.covers y) :
    (Cert.sub a b).covers (x-y) := by
  rw [sub_eq_add_neg]
  exact Box.add_ok hx (Box.neg_ok hy)

theorem mul_box (a b : I) :
    (Cert.mul a b).toBox = Box.mul S a.toBox b.toBox := by
  simp only [I.toBox,Cert.mul,Cert.div,Box.mul,Box.quotient,Box.corners,Box.hull,Box.unit]

theorem I.covers.mul (hx : a.covers x) (hy : b.covers y) :
    (Cert.mul a b).covers (x*y) := by
  unfold I.covers
  rw [mul_box]
  exact Box.mul_ok Spos hx hy

theorem I.covers.neg (hx : a.covers x) (h : a.hi < 0) : x < 0 := by
  have he : x * (S:ℝ) ≤ a.hi := hx.2
  exact neg_of_mul_neg_left (he.trans_lt (by exact_mod_cast h)) Spos'.le

theorem I.covers.pos (hx : a.covers x) (h : 0 < a.lo) : 0 < x := by
  have he : (a.lo:ℝ) ≤ x * S := hx.1
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast h) he) Spos'.le

theorem I.covers.cap (hx : a.covers x) {p : Int} (h : -p ≤ a.lo ∧ a.hi ≤ p)
    (hp : p < 3*S) : |x| < 3 := by
  have hx₁ : (a.lo:ℝ) ≤ x*S := hx.1
  have hx₂ : x * (S:ℝ) ≤ a.hi := hx.2
  have e₁ : -(3*(S:ℝ)) < (a.lo:ℝ) := by exact_mod_cast (neg_lt_neg hp).trans_le h.1
  have e₂ : (a.hi:ℝ) < 3*(S:ℝ) := by exact_mod_cast h.2.trans_lt hp
  rw [abs_lt]
  exact ⟨lt_of_mul_lt_mul_right (by rw [neg_mul]; exact e₁.trans_le hx₁) Spos'.le,
    lt_of_mul_lt_mul_right (hx₂.trans_lt e₂) Spos'.le⟩

def Model.accel (m : Model) : ℝ → ℝ → ℝ :=
  let δ := (m.sign:ℝ) / 100
  Enclosure.accel (-6.890625 + δ) ((if m == .smallB then 12 else 10.954931640625) + δ)
    (0.05+δ) (m.sign * 7 / 1000)

theorem acceleration (m : Model) (hx : a.covers x) (hv : b.covers y) :
    (acc m a b).covers (m.accel x y) := by
  let δ := (m.sign:ℝ) / 100
  have hc : m.c.covers (0.05 + δ) := by
    unfold Model.c
    convert! rational (by decide : (0:Int) < 100) using 1
    unfold δ
    push_cast
    ring
  have hb : m.b.covers (-3 * ((if m == .smallB then 12 else 10.954931640625) + δ)) := by
    unfold Model.b
    convert! rational (by decide : (0:Int) < 1000000000000) using 1
    unfold δ
    split <;> push_cast <;> ring
  have ha : m.a.covers (5 * (-6.890625 + δ)) := by
    unfold Model.a
    convert! rational (by decide : (0:Int) < 1000000) using 1
    unfold δ
    push_cast
    ring
  have hm : (point (-7*S)).covers (-7) := by
    simp [I.covers,I.toBox,Box.Has,Box.raw,point]
  have hu : m.u.covers ((m.sign:ℝ)*7/1000) := by
    unfold Model.u
    convert! rational (by decide : (0:Int) < 1000) using 1
    push_cast
    ring
  have he : (box 15 1000).covers 0.015 := by
    convert! rational (a := 15) (by decide : (0:Int) < 1000) using 1
    norm_num
  have hz := hx.mul hx
  have hg := (hu.sub hx).sub ((he.mul (hc.sub (hz.mul (hb.sub (hz.mul (ha.sub
      (hz.mul hm))))))).mul hv)
  convert! hg using 1
  unfold Model.accel Enclosure.accel δ
  ring

theorem unit_time {t : ℝ} (h : t ∈ Icc 0 (1/64 : ℝ)) : time.covers t := by
  have ht : (1/64:ℝ)*S = (H:ℝ) := by norm_num [S,H]
  exact ⟨by simpa [I.toBox,time] using mul_nonneg h.1 Spos'.le,
    (mul_le_mul_of_nonneg_right h.2 Spos'.le).trans_eq ht⟩

theorem actual_tube {r : Record} {m : Model} {u v : ℝ → ℝ}
    (hg : Fast.Guard m r) (sol : Arc u v m.accel (1/64))
    (hx : r.x.covers (u 0)) (hv : r.v.covers (v 0)) :
    ∀ t ∈ Icc (0:ℝ) (1/64), r.X.covers (u t) ∧ r.V.covers (v t) := by
  have h := tube sol (Box.open_window r.X.toBox S) (Box.open_window r.V.toBox S)
    ⟨Box.strict_ok (B := r.x.toBox) hg.sx hx,Box.strict_ok (B := r.v.toBox) hg.sv hv⟩
  have H := h (fun t ht x hx' y hy' => by
    have hx'' : r.X.covers x := Box.close_window hx'
    have hy'' : r.V.covers y := Box.close_window hy'
    exact ⟨Box.strict_ok (B := (add r.x (mul time r.V)).toBox) hg.gx (hx.add ((unit_time ht).mul hy'')),
      Box.strict_ok (B := (add r.v (mul time (acc m r.X r.V))).toBox) hg.gv
        (hv.add ((unit_time ht).mul (acceleration m hx'' hy'')))⟩)
  intro t ht
  exact ⟨Box.close_window (H _ ht).1,Box.close_window (H _ ht).2⟩

end Rotor.Cert
end
