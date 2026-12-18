import Enclosure

/-!
Normalized Lie derivatives of polynomial observables.  The syntax is used
only to construct jets from the two original equations.  No regularity or
higher derivative estimates for a solution are assumed.
-/
open Set
noncomputable section
namespace Rotor.Enclosure

inductive Expr where
  | pos
  | vel
  | const (c : ℝ)
  | sub (e f : Expr)
  | mul (e f : Expr)

namespace Expr

def eval : Expr → ℝ → ℝ → ℝ
  | pos, a, _ => a
  | vel, _, b => b
  | const c, _, _ => c
  | sub e f, a, b => e.eval a b - f.eval a b
  | mul e f, a, b => e.eval a b * f.eval a b

def lie (A : Expr) : Expr → Expr
  | pos => vel
  | vel => A
  | const _ => const 0
  | sub e f => sub (lie A e) (lie A f)
  | mul e f => sub (mul (lie A e) f) (sub (const 0) (mul e (lie A f)))

def jet (A e : Expr) : ℕ → Expr
  | 0 => e
  | k+1 => mul (const (((k:ℝ)+1)⁻¹)) (lie A (jet A e k))

variable {x v : ℝ → ℝ} {A : Expr} {h : ℝ}

theorem continuous (sol : Arc x v A.eval h) (e : Expr) :
    ContinuousOn (fun s => e.eval (x s) (v s)) (Icc 0 h) := by
  induction e with
  | pos => exact sol.cx
  | vel => exact sol.cv
  | const _ => exact continuousOn_const
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j

theorem differentiate (sol : Arc x v A.eval h) (e : Expr) {s : ℝ} (hs : s ∈ Ioo 0 h) :
    HasDerivAt (fun r => e.eval (x r) (v r)) ((lie A e).eval (x s) (v s)) s := by
  induction e with
  | pos => exact sol.dx s hs
  | vel => exact sol.dv s hs
  | const c => exact hasDerivAt_const s c
  | sub _ _ i j => exact i.sub j
  | mul e f i j =>
    simp only [lie,eval,zero_sub,sub_neg_eq_add]
    exact i.mul j

theorem expansion (sol : Arc x v A.eval h) (e : Expr) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 h) :
    ∃ s ∈ Ioo 0 t, e.eval (x t) (v t) =
      partialSum (fun k r => (jet A e k).eval (x r) (v r)) t n 0 +
        (jet A e (n+1)).eval (x s) (v s) * t^(n+1) := by
  let p := fun k r => (jet A e k).eval (x r) (v r)
  have hd : ∀ k ≤ n, ∀ s ∈ Ioo 0 h, HasDerivAt (p k) (((k:ℝ)+1) * p (k+1) s) s := by
    intro k _ s hs
    have hp : (k:ℝ)+1 ≠ 0 := by positivity
    have he : ((k:ℝ)+1) * p (k+1) s = (lie A (jet A e k)).eval (x s) (v s) := by
      simp only [p,jet,eval,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
    rw [he]
    exact differentiate sol (jet A e k) hs
  exact taylor (p := p) n (fun k _ => continuous sol (jet A e k)) hd ht

/-- Outward bounds on a single polynomial over the tube give the remainder
bound at every point in a step.  Bounds on x and v need independent witnesses. -/
theorem enclose {X V : Set ℝ} (sol : Arc x v A.eval h) (e : Expr) (n : ℕ)
    (hx : IsOpen X) (hv : IsOpen V) (init : x 0 ∈ X ∧ v 0 ∈ V)
    (inside : ∀ t ∈ Icc 0 h, ∀ a ∈ X, ∀ b ∈ V,
      x 0 + t*b ∈ X ∧ v 0 + t*A.eval a b ∈ V)
    {l u : ℝ} (bound : ∀ a ∈ X, ∀ b ∈ V, (jet A e (n+1)).eval a b ∈ Icc l u)
    {t : ℝ} (ht : t ∈ Ioc 0 h) :
    let y := partialSum (fun k r => (jet A e k).eval (x r) (v r)) t n 0
    e.eval (x t) (v t) ∈ Icc (y + l*t^(n+1)) (y + u*t^(n+1)) := by
  obtain ⟨s,hs,he⟩ := expansion sol e n ht
  obtain ⟨ax,av⟩ := tube sol hx hv init inside s ⟨hs.1.le,hs.2.le.trans ht.2⟩
  obtain ⟨lo,hi⟩ := bound _ ax _ av
  have hp := (pow_pos ht.1 (n+1)).le
  dsimp only
  rw [he]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right lo hp),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hi hp)⟩

def model (a b c U : ℝ) : Expr :=
  let w := mul pos pos
  let d := sub (const c) (mul w (sub (const (-3*b))
    (mul w (sub (const (5*a)) (mul w (const (-7)))))))
  sub (sub (const U) pos) (mul (mul (const 0.015) d) vel)

theorem model_eval (a b c U : ℝ) : (model a b c U).eval = accel a b c U := by
  funext X V
  simp only [model,eval,accel]
  ring

/-- Descending Horner evaluation, starting with a separate remainder coefficient. -/
def horner (p : ℕ → ℝ) (t : ℝ) : ℕ → ℝ → ℝ
  | 0, r => p 0 + t*r
  | n+1, r => horner p t n (p (n+1) + t*r)

theorem horner_eq (p : ℕ → ℝ → ℝ) (t : ℝ) (n : ℕ) (r : ℝ) :
    horner (fun k => p k 0) t n r = partialSum p t n 0 + r*t^(n+1) := by
  induction n generalizing r with
  | zero => simp only [horner, partialSum]; ring
  | succ n ih =>
    rw [horner, ih, partialSum, sub_zero]
    ring

/-- Exact real specification for a Horner evaluation over a closed step.
The first n+1 coefficients use the initial point.  Only the last coefficient
is evaluated at a point in the tube. -/
theorem horner_step (sol : Arc x v A.eval h) (e : Expr) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    ∃ s ∈ Icc 0 t, e.eval (x t) (v t) =
      horner (fun k => (jet A e k).eval (x 0) (v 0)) t n
        ((jet A e (n+1)).eval (x s) (v s)) := by
  let p := fun k r => (jet A e k).eval (x r) (v r)
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    have hz := (horner_eq p 0 n (p (n+1) 0)).symm
    simp only [sum_at_target, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero] at hz
    exact ⟨0, ⟨le_rfl, le_rfl⟩, hz⟩
  obtain ⟨s,hs,he⟩ := expansion sol e n ⟨hp,ht.2⟩
  exact ⟨s, ⟨hs.1.le,hs.2.le⟩, he.trans (horner_eq p t n (p (n+1) s)).symm⟩

theorem corner_order15 (sol : Arc x v corner (1/64)) (hx : x 0 = 2.2) (hv : v 0 = 0)
    (e : Expr) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/64)) :
    let B := model (-6.900625) 10.944931640625 0.04 (-0.007)
    ∃ a ∈ Ioo (2.199:ℝ) 2.201, ∃ b ∈ Ioo (-0.04:ℝ) 0.04,
      e.eval (x t) (v t) = horner (fun k => (jet B e k).eval 2.2 0) t 14
        ((jet B e 15).eval a b) := by
  let B := model (-6.900625) 10.944931640625 0.04 (-0.007)
  have sol' : Arc x v B.eval (1/64) := by rw [show B.eval = corner from model_eval _ _ _ _]; exact sol
  obtain ⟨s,hs,he⟩ := horner_step sol' e 14 ht
  obtain ⟨ha,hb⟩ := corner_tube sol hx hv s ⟨hs.1,hs.2.trans ht.2⟩
  rw [hx,hv] at he
  exact ⟨x s,ha,v s,hb,he⟩

end Expr
end Rotor.Enclosure
