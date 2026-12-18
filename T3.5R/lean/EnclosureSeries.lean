import EnclosureBox
import Mathlib.Data.Nat.Factorial.Basic

/-! The normalized jets used in Taylor's formula satisfy the Cauchy product
rule at every state. This proof uses polynomial differentiation only. -/
open Finset
noncomputable section
namespace Rotor.Enclosure.Expr

theorem weighted_sum (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), ((i:ℝ)+1)*a (i+1)*b (n-i)) +
    (∑ i ∈ range (n+1), a i * (((↑(n-i):ℝ)+1) * b (n-i+1))) =
    ((n:ℝ)+1) * ∑ i ∈ range (n+2), a i * b (n+1-i) := by
  let f := fun i : ℕ => a i * b (n+1-i)
  have left : (∑ i ∈ range (n+1), ((i:ℝ)+1)*a (i+1)*b (n-i)) =
      ∑ i ∈ range (n+2), (i:ℝ)*f i := by
    rw [sum_range_succ' (fun i => (i:ℝ)*f i) (n+1)]
    simp [f,mul_assoc]
  have right : (∑ i ∈ range (n+1), a i * (((↑(n-i):ℝ)+1) * b (n-i+1))) =
      ∑ i ∈ range (n+2), ((n:ℝ)+1-i)*f i := by
    rw [sum_range_succ (fun i => ((n:ℝ)+1-i)*f i) (n+1)]
    simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [Nat.cast_sub hl, Nat.succ_sub hl]
    ring
  rw [left,right,← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  ring

variable (A : Expr) (x v : ℝ)

/-- The same normalized derivative with the division performed last. -/
def coeff : ℕ → Expr → ℝ
  | 0, e => e.eval x v
  | n+1, e => coeff n (lie A e) / ((n:ℝ)+1)

theorem coeff_lie (i : ℕ) (e : Expr) :
    coeff A x v i (lie A e) = ((i:ℝ)+1)*coeff A x v (i+1) e := by
  change coeff A x v i (lie A e) =
    ((i:ℝ)+1) * (coeff A x v i (lie A e) / ((i:ℝ)+1))
  have h : (i:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem coeff_sub (n : ℕ) (e f : Expr) :
    coeff A x v n (sub e f) = coeff A x v n e - coeff A x v n f := by
  induction n generalizing e f with
  | zero => rfl
  | succ n ih => simp only [coeff,lie,ih,sub_div]

theorem coeff_zero (n : ℕ) : coeff A x v n (const 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coeff,lie,ih]

theorem coeff_const (n : ℕ) (c : ℝ) : coeff A x v (n+1) (const c) = 0 := by
  simp only [coeff,lie,coeff_zero,zero_div]

theorem coeff_mul (n : ℕ) (e f : Expr) :
    coeff A x v n (mul e f) =
      ∑ i ∈ range (n+1), coeff A x v i e * coeff A x v (n-i) f := by
  induction n generalizing e f with
  | zero => simp [coeff,eval]
  | succ n ih =>
    rw [coeff,lie,coeff_sub,coeff_sub,coeff_zero,zero_sub,sub_neg_eq_add,
      ih,ih]
    simp only [coeff_lie]
    rw [weighted_sum (fun i => coeff A x v i e) (fun i => coeff A x v i f) n]
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    exact mul_div_cancel_left₀ _ h

theorem coeff_scale (n : ℕ) (c : ℝ) (e : Expr) :
    coeff A x v n (mul (const c) e) = c * coeff A x v n e := by
  rw [coeff_mul,sum_range_succ']
  simp [coeff,lie,coeff_zero,eval]

theorem transport (n k : ℕ) (e : Expr) :
    coeff A x v k (jet A e n) * (k.factorial:ℝ) * (n.factorial:ℝ) =
      coeff A x v (n+k) e * ((n+k).factorial:ℝ) := by
  induction n generalizing k with
  | zero => simp [jet]
  | succ n ih =>
    rw [jet,coeff_scale,coeff_lie,show n+1+k = n+(k+1) by omega,← ih (k+1)]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp

theorem jet_eq (n : ℕ) (e : Expr) : (jet A e n).eval x v = coeff A x v n e := by
  have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  apply mul_right_cancel₀ h
  simpa only [coeff,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.add_zero] using transport A x v n 0 e

theorem jet_mul (n : ℕ) (e f : Expr) :
    (jet A (mul e f) n).eval x v =
      ∑ i ∈ range (n+1), (jet A e i).eval x v * (jet A f (n-i)).eval x v := by
  simp only [jet_eq,coeff_mul]

theorem jet_step (n : ℕ) (e : Expr) :
    (jet A e (n+1)).eval x v = (jet A (lie A e) n).eval x v / ((n:ℝ)+1) := by
  rw [jet_eq,jet_eq,coeff]

theorem jet_pos (n : ℕ) :
    (jet A pos (n+1)).eval x v = (jet A vel n).eval x v / ((n:ℝ)+1) :=
  jet_step A x v n pos

theorem jet_vel (n : ℕ) :
    (jet A vel (n+1)).eval x v = (jet A A n).eval x v / ((n:ℝ)+1) :=
  jet_step A x v n vel

theorem jet_box {S : ℤ} (hs : 0 < S) (n : ℕ) (e f : Expr) {p q : ℕ → Box}
    (hp : ∀ i ≤ n, (p i).Has S ((jet A e i).eval x v))
    (hq : ∀ i ≤ n, (q i).Has S ((jet A f i).eval x v)) :
    (Box.convolution S p q n).Has S ((jet A (mul e f) n).eval x v) := by
  rw [jet_mul]
  exact Box.convolution_ok hs n hp hq

/-- Coefficient extraction from a polynomial using integer convolution.
The coordinate arrays contain all orders through the requested index. -/
def series (S : ℤ) (R : ℝ → Box) (p q : ℕ → Box) : Expr → ℕ → Box
  | pos, i => p i
  | vel, i => q i
  | const c, i => if i = 0 then R c else Box.unit 0
  | sub e f, i => Box.add (series S R p q e i) (Box.neg (series S R p q f i))
  | mul e f, i => Box.convolution S (series S R p q e) (series S R p q f) i

variable {S : ℤ} {R : ℝ → Box} {p q : ℕ → Box}

theorem series_ok (hs : 0 < S) (hr : ∀ c, (R c).Has S c) (e : Expr) (n : ℕ)
    (hp : ∀ i ≤ n, (p i).Has S ((jet A pos i).eval x v))
    (hq : ∀ i ≤ n, (q i).Has S ((jet A vel i).eval x v)) :
    (series S R p q e n).Has S ((jet A e n).eval x v) := by
  induction e generalizing n with
  | pos => exact hp _ le_rfl
  | vel => exact hq _ le_rfl
  | const c =>
    cases n with
    | zero => exact hr c
    | succ n =>
      rw [jet_eq,coeff_const]
      simp [series,Box.Has,Box.raw,Box.unit]
  | sub e f i j =>
    rw [jet_eq,coeff_sub,← jet_eq,← jet_eq,sub_eq_add_neg]
    exact Box.add_ok (i n hp hq) (Box.neg_ok (j n hp hq))
  | mul e f i j =>
    exact jet_box A x v hs n e f
      (p := series S R p q e) (q := series S R p q f)
      (fun k hk => i k (fun m hm => hp m (hm.trans hk)) (fun m hm => hq m (hm.trans hk)))
      (fun k hk => j k (fun m hm => hp m (hm.trans hk)) (fun m hm => hq m (hm.trans hk)))

/-- Any finite table satisfying the two integer recursions contains both
true normalized jets, for the initial point or for any point in the tube. -/
theorem table_ok (hs : 0 < S) (hr : ∀ c, (R c).Has S c)
    (hx : (p 0).Has S x) (hv : (q 0).Has S v) (n : ℕ)
    (px : ∀ k < n, p (k+1) = (q k).quotient ((k:ℤ)+1))
    (qv : ∀ k < n, q (k+1) = (series S R p q A k).quotient ((k:ℤ)+1)) :
    ∀ i ≤ n, (p i).Has S ((jet A pos i).eval x v) ∧
      (q i).Has S ((jet A vel i).eval x v) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact ⟨hx,hv⟩
    | succ k =>
      have ck := series_ok A x v hs hr A k
        (p := p) (q := q)
        (fun m hm => (ih m (Nat.lt_succ_of_le hm) (hm.trans (Nat.le_of_succ_le hi))).1)
        (fun m hm => (ih m (Nat.lt_succ_of_le hm) (hm.trans (Nat.le_of_succ_le hi))).2)
      have hk := (ih k (Nat.lt_succ_self _) (Nat.le_of_succ_le hi)).2
      have hd : 0 < (k:ℤ)+1 := by positivity
      rw [px k hi,qv k hi,jet_pos,jet_vel]
      constructor
      · simpa using Box.quotient_ok hd hk
      · simpa using Box.quotient_ok hd ck

end Rotor.Enclosure.Expr
