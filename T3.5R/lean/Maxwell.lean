import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elimination in the limiting two-extrema system. The statements here use
the actual critical-point equations for the polynomial, not numerical roots. -/
namespace Septic.Maxwell
noncomputable section
def F (p A B c x : ℝ) := p*x^7 + A*x^5 + B*x^3 + c*x
def P (p A B c x : ℝ) := 7*p*x^6 + 5*A*x^4 + 3*B*x^2 + c
def L (p A B x : ℝ) := 42*p*x^5 + 20*A*x^3 + 6*B*x
def W (p A u v : ℝ) := 5*A + 7*p*(u^2+v^2+u^2)
def J (p A u v : ℝ) := A+2*p*(u^2+v^2)
def rowA (u v : ℝ) := 5*u^4-(u^5+v^5)/(u+v)
def rowB (u v : ℝ) := 3*u^2-(u^3+v^3)/(u+v)
def volume (u v : ℝ) := rowA u v * rowB v u - rowA v u * rowB u v

variable {p A B c u v : ℝ}

theorem deriv_F (x : ℝ) : HasDerivAt (F p A B c) (P p A B c x) x := by
  have h := hasDerivAt_id' x
  have ht := ((((h.pow 7).const_mul p).add ((h.pow 5).const_mul A)).add
    ((h.pow 3).const_mul B)).add (h.const_mul c)
  convert ht using 1
  all_goals try rfl
  unfold P
  ring

theorem deriv_P (x : ℝ) : HasDerivAt (P p A B c) (L p A B x) x := by
  have h := hasDerivAt_id' x
  have ht := ((((h.pow 6).const_mul (7*p)).add ((h.pow 4).const_mul (5*A))).add
    ((h.pow 2).const_mul (3*B))).add_const c
  convert ht using 1
  all_goals try rfl
  unfold L
  ring

structure Balance (p A B c u v : ℝ) : Prop where
  hu : 0 < u
  huv : u < v
  left : P p A B c u = 0
  right : P p A B c v = 0
  level : F p A B c u + F p A B c v = 0

theorem coefficients (h : Balance p A B c u v) :
    3*B = 7*p*u^2*v^2-(5*A+7*p*(u^2+v^2))*(u^2+v^2) ∧
    c = (5*A+7*p*(u^2+v^2))*u^2*v^2 := by
  have he : v^2-u^2 ≠ 0 := by
    have := mul_pos (sub_pos.mpr h.huv) (add_pos (h.hu.trans h.huv) h.hu)
    apply ne_of_gt
    linarith only [this]
  have hb : 3*B = 7*p*u^2*v^2-(5*A+7*p*(u^2+v^2))*(u^2+v^2) := by
    apply mul_left_cancel₀ he
    have hl := h.left
    have hr := h.right
    unfold P at hl hr
    linarith only [hl,hr]
  refine ⟨hb, ?_⟩
  have hl := h.left
  unfold P at hl
  rw [hb] at hl
  linarith only [hl]

theorem shape (h : Balance p A B c u v) :
    J p A u v * (u^2-3*u*v+v^2) = -p*u^2*v^2 := by
  obtain ⟨hb,hc⟩ := coefficients h
  have eq := h.level
  unfold F at eq
  rw [hc] at eq
  have hs := pow_pos (add_pos h.hu (h.hu.trans h.huv)) 3
  apply mul_left_cancel₀ hs.ne'
  unfold J
  linarith only [eq,congrArg (fun t : ℝ => t*(u^3+v^3)) hb]

theorem curvatures (h : Balance p A B c u v) :
    L p A B u = 2*u*(u^2-v^2)*W p A u v ∧
    L p A B v = 2*v*(v^2-u^2)*W p A v u := by
  have hb := (coefficients h).1
  unfold L W
  constructor
  · linarith only [congrArg (fun t : ℝ => t*u) hb]
  · linarith only [congrArg (fun t : ℝ => t*v) hb]

theorem row_volume (h : Balance p A B c u v) :
    volume u v * J p A u v = -2*p*(v-u)*(u+v)^3*u^2*v^2 := by
  have hs := add_pos h.hu (h.hu.trans h.huv)
  have he : volume u v = 2*(v-u)*(u+v)^3*(u^2-3*u*v+v^2) := by
    unfold volume rowA rowB
    rw [show v+u = u+v from add_comm v u]
    field_simp
    ring
  rw [he, mul_assoc, mul_comm (u^2-3*u*v+v^2), shape h]
  ring

def hessEntry (u v l r x y z w : ℝ) := (x*y/l+z*w/r)/(u+v)
def determinant (u v l r : ℝ) :=
  hessEntry u v l r (rowA u v) (rowA u v) (rowA v u) (rowA v u) *
  hessEntry u v l r (rowB u v) (rowB u v) (rowB v u) (rowB v u) -
  (hessEntry u v l r (rowA u v) (rowB u v) (rowA v u) (rowB v u))^2

theorem factorization {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) (hs : 0 < u+v) :
    determinant u v l r = (volume u v)^2 / ((u+v)^2*l*r) := by
  unfold determinant hessEntry volume
  field_simp
  ring

def closedForm (p A u v : ℝ) :=
  -(p^2*(u*v)^3*(u+v)^2) / ((J p A u v)^2 * W p A u v * W p A v u)

theorem det_formula (h : Balance p A B c u v) (ha : 0 < A) (hp : 0 ≤ p) :
    determinant u v (L p A B u) (L p A B v) = closedForm p A u v := by
  have hu := h.hu
  have hv := hu.trans h.huv
  have hs := add_pos hu hv
  have hd := sub_pos.mpr h.huv
  have hj : 0 < J p A u v := by unfold J; positivity
  have hw : 0 < W p A u v := by unfold W; positivity
  have hw' : 0 < W p A v u := by unfold W; positivity
  obtain ⟨hl,hr⟩ := curvatures h
  rw [hl,hr,show u^2-v^2 = -((v-u)*(u+v)) by ring,show v^2-u^2 = (v-u)*(u+v) by ring]
  rw [factorization (by exact mul_ne_zero (mul_ne_zero (by positivity)
    (neg_ne_zero.mpr (mul_pos hd hs).ne')) hw.ne') (by positivity) hs]
  rw [(eq_div_iff hj.ne').mpr (row_volume h)]
  unfold closedForm
  field_simp

theorem negative (h : Balance p A B c u v) (ha : 0 < A) (hp : 0 < p) :
    determinant u v (L p A B u) (L p A B v) < 0 := by
  rw [det_formula h ha hp.le]
  have hu := h.hu
  have hv := hu.trans h.huv
  unfold closedForm J W
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
end
end Septic.Maxwell
