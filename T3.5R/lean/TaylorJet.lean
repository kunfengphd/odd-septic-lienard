import TaylorTable
import CertReal

/-! Convert every stored integer recurrence to normalized derivatives.
The convolution sums and the two scalar products are rounded in exactly
the order of the supplied computation. -/
open Set Rotor.Enclosure
noncomputable section
namespace Rotor.Cert.Taylor

variable {A e f : Expr} {x v y : ℝ} {p q : ℕ → I} {n : ℕ} {a : I}

theorem coeff_right (A : Expr) (x v : ℝ) (n : ℕ) (e : Expr) (c : ℝ) :
    Expr.coeff A x v n (.mul e (.const c)) = Expr.coeff A x v n e * c := by
  rw [Expr.coeff_mul,Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range n,
      Expr.coeff A x v i e * Expr.coeff A x v (n-i) (.const c) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'
    rw [hk,Expr.coeff_const,mul_zero]
  rw [hz,zero_add,Nat.sub_self]
  rfl

theorem sum_ok {u : ℕ → ℝ} (hp : ∀ i < n, (p i).covers (u i)) :
    (sum p n).covers (∑ i ∈ Finset.range n, u i) := by
  induction n with
  | zero => simp [sum,zero,point,I.covers,I.toBox,Box.Has,Box.raw]
  | succ n ih =>
    rw [Finset.sum_range_succ,sum]
    exact (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))).add (hp n (Nat.lt_succ_self n))

def Jets (A : Expr) (x v : ℝ) (p : ℕ → I) (e : Expr) (n : ℕ) :=
  ∀ i ≤ n, (p i).covers (Expr.coeff A x v i e)

theorem Jets.const (hy : a.covers y) : Jets A x v (cc a) (.const y) n := by
  intro i _
  cases i with
  | zero => exact hy
  | succ i =>
    rw [Expr.coeff_const]
    simp [cc,zero,point,I.covers,I.toBox,Box.Has,Box.raw]

theorem Jets.sub (he : Jets A x v p e n) (hf : Jets A x v q f n) :
    Jets A x v (fun i => Cert.sub (p i) (q i)) (.sub e f) n := by
  intro i hi
  rw [Expr.coeff_sub]
  exact (he i hi).sub (hf i hi)

theorem Jets.left (he : Jets A x v p e n) (ha : a.covers y) :
    Jets A x v (fun i => mul a (p i)) (.mul (.const y) e) n := by
  intro i hi
  rw [Expr.coeff_scale]
  exact ha.mul (he i hi)

theorem Jets.right (he : Jets A x v p e n) (ha : a.covers y) :
    Jets A x v (fun i => mul (p i) a) (.mul e (.const y)) n := by
  intro i hi
  rw [coeff_right]
  exact (he i hi).mul ha

theorem Jets.conv (he : Jets A x v p e n) (hf : Jets A x v q f n) :
    Jets A x v (cv p q) (.mul e f) n := by
  intro i hi
  rw [Expr.coeff_mul,cv]
  apply sum_ok
  intro j hj
  exact (he j ((Nat.le_of_lt_succ hj).trans hi)).mul (hf _ ((Nat.sub_le i j).trans hi))

theorem Jets.change (he : Jets A x v p e n) (h : ∀ i ≤ n, q i = p i) : Jets A x v q e n := by
  intro i hi
  rw [h i hi]
  exact he i hi

theorem quotient (hy : a.covers y) (i : ℕ) :
    (div a ((i:ℤ)+1)).covers (y / ((i:ℝ)+1)) := by
  have hd : 0 < (i:ℤ)+1 := by positivity
  simpa [I.covers,I.toBox,div,Box.quotient] using
    (Box.quotient_ok (B := a.toBox) (S := S) hd hy)

def shift (m : Model) : ℝ := (m.sign : ℝ) / 100
def frictionA (m : Model) := -6.890625 + shift m
def frictionB (m : Model) := (if m == .smallB then 12 else 10.954931640625) + shift m
def frictionC (m : Model) := 0.05 + shift m
def load (m : Model) : ℝ := (m.sign:ℝ) * 7 / 1000
def expr (m : Model) := Expr.model (frictionA m) (frictionB m) (frictionC m) (load m)

theorem expr_eval (m : Model) : (expr m).eval = m.accel := Expr.model_eval _ _ _ _

theorem constants (m : Model) :
    m.a.covers (5 * frictionA m) ∧ m.b.covers (-3 * frictionB m) ∧
    m.c.covers (frictionC m) ∧ m.u.covers (load m) ∧
    (point (-7*S)).covers (-7) ∧ (box 15 1000).covers 0.015 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Model.a
    convert! rational (by decide : (0:Int) < 1000000) using 1
    unfold frictionA shift
    push_cast
    ring
  · unfold Model.b
    convert! rational (by decide : (0:Int) < 1000000000000) using 1
    unfold frictionB shift
    split <;> push_cast <;> ring
  · unfold Model.c
    convert! rational (by decide : (0:Int) < 100) using 1
    unfold frictionC shift
    push_cast
    ring
  · unfold Model.u
    convert! rational (by decide : (0:Int) < 1000) using 1
    unfold load
    push_cast
    ring
  · simp [I.covers,I.toBox,Box.Has,Box.raw,point]
  · convert! rational (a := 15) (by decide : (0:Int) < 1000) using 1
    norm_num

variable {m : Model} {t : Table} {b : I} {k : ℕ}

theorem Recurrence.accel (h : Recurrence m a b n t) (hk : k < n)
    (hx : Jets A x v t.p .pos k) (hv : Jets A x v t.q .vel k) :
    (sub (sub (cc m.u k) (t.p k)) (cv t.r t.q k)).covers (Expr.coeff A x v k (expr m)) := by
  obtain ⟨ha,hb,hc,hu,hm,he⟩ := constants m
  have hz := (hx.conv hx).change (q := t.z) (fun i hi => h.z i (hi.trans_lt hk))
  have hg := ((Jets.const ha).sub (hz.right hm)).change (q := t.g)
    (fun i hi => h.g i (hi.trans_lt hk))
  have hj := ((Jets.const hb).sub (hz.conv hg)).change (q := t.j)
    (fun i hi => h.j i (hi.trans_lt hk))
  have hr := (((Jets.const hc).sub (hz.conv hj)).left he).change (q := t.r)
    (fun i hi => h.r i (hi.trans_lt hk))
  exact (((Jets.const hu).sub hx).sub (hr.conv hv)) k le_rfl

theorem Recurrence.sound (h : Recurrence m a b n t) (hx : a.covers x) (hv : b.covers v) :
    ∀ i ≤ n, (t.p i).covers ((Expr.jet (expr m) .pos i).eval x v) ∧
      (t.q i).covers ((Expr.jet (expr m) .vel i).eval x v) := by
  simp only [Expr.jet_eq]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => rw [h.p0,h.q0]; exact ⟨hx,hv⟩
    | succ k =>
      have hx' : Jets (expr m) x v t.p .pos k := fun j hj =>
        (ih j (Nat.lt_succ_of_le hj) (hj.trans (Nat.le_of_succ_le hi))).1
      have hv' : Jets (expr m) x v t.q .vel k := fun j hj =>
        (ih j (Nat.lt_succ_of_le hj) (hj.trans (Nat.le_of_succ_le hi))).2
      rw [h.p k hi,h.q k hi]
      exact ⟨quotient (hv' k le_rfl) k,quotient (h.accel hi hx' hv') k⟩

end Rotor.Cert.Taylor
