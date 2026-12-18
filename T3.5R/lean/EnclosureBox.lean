import EnclosureJet

/-! Signed integer boxes.  A single positive scale S is shared by all boxes.
The endpoints are exact integers.  The multiplication and quotient below
round outwards by Euclidean division, including when an endpoint is negative. -/
open Set
namespace Rotor.Enclosure

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

namespace Box

def raw (B : Box) (x : ℝ) : Prop := (B.lo:ℝ) ≤ x ∧ x ≤ (B.hi:ℝ)
def Has (B : Box) (S : ℤ) (x : ℝ) : Prop := B.raw (x * S)

def unit (m : ℤ) : Box := ⟨m,m⟩
def hull (B C : Box) : Box := ⟨min B.lo C.lo, max B.hi C.hi⟩
def add (B C : Box) : Box := ⟨B.lo + C.lo, B.hi + C.hi⟩
def neg (B : Box) : Box := ⟨-B.hi, -B.lo⟩
def quotient (B : Box) (d : ℤ) : Box := ⟨B.lo/d, -((-B.hi)/d)⟩
def corners (B C : Box) : Box :=
  hull (hull (unit (B.lo*C.lo)) (unit (B.lo*C.hi)))
       (hull (unit (B.hi*C.lo)) (unit (B.hi*C.hi)))
def mul (S : ℤ) (B C : Box) : Box := (corners B C).quotient S
def rational (S a d : ℤ) : Box := (unit (a*S)).quotient d

variable {S d : ℤ} {B C D : Box} {x y : ℝ}

theorem add_ok (hb : B.Has S x) (hc : C.Has S y) : (add B C).Has S (x+y) := by
  unfold Has raw at *
  simp only [add, Int.cast_add, add_mul]
  exact ⟨add_le_add hb.1 hc.1,add_le_add hb.2 hc.2⟩

theorem neg_ok (hb : B.Has S x) : B.neg.Has S (-x) := by
  unfold Has raw at *
  simp only [neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg hb.2,neg_le_neg hb.1⟩

theorem floor_bounds (a : ℤ) (hd : 0 < d) :
    (a:ℝ) - d < ((a/d:ℤ):ℝ)*d ∧ ((a/d:ℤ):ℝ)*d ≤ a := by
  constructor
  · exact_mod_cast Int.lt_ediv_mul a hd
  · exact_mod_cast Int.ediv_mul_le a hd.ne'

theorem quotient_raw (hd : 0 < d) (hb : B.raw (x*d)) : (B.quotient d).raw x := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ := (floor_bounds B.lo hd).2
  have h₂ := (floor_bounds (-B.hi) hd).2
  rw [Int.cast_neg] at h₂
  unfold raw at *
  simp only [quotient, Int.cast_neg]
  constructor
  · exact le_of_mul_le_mul_right (h₁.trans hb.1) hp
  · apply le_of_mul_le_mul_right _ hp
    rw [neg_mul]
    linarith only [h₂,hb.2]

theorem quotient_ok (hd : 0 < d) (hb : B.Has S x) : (B.quotient d).Has S (x/d) := by
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  apply quotient_raw hd
  rw [mul_right_comm, div_mul_cancel₀ _ hp]
  exact hb

theorem rational_ok (S a : ℤ) (hd : 0 < d) : (rational S a d).Has S ((a:ℝ)/d) := by
  apply quotient_ok hd
  simp [Has,raw,unit]

theorem hull_left (hb : B.raw x) : (hull B C).raw x := by
  unfold raw at *
  exact ⟨le_trans (by change ((min B.lo C.lo:ℤ):ℝ) ≤ (B.lo:ℝ); exact_mod_cast min_le_left B.lo C.lo) hb.1,
    le_trans hb.2 (by change (B.hi:ℝ) ≤ ((max B.hi C.hi:ℤ):ℝ); exact_mod_cast le_max_left B.hi C.hi)⟩

theorem hull_right (hc : C.raw x) : (hull B C).raw x := by
  rw [show hull B C = hull C B by simp [hull, min_comm, max_comm]]
  exact hull_left hc

theorem segment (hb : B.raw x) (h₁ : D.raw (B.lo*y)) (h₂ : D.raw (B.hi*y)) :
    D.raw (x*y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right hb.1 hy),
      (mul_le_mul_of_nonneg_right hb.2 hy).trans h₂.2⟩
  · exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb.2 hy),
      (mul_le_mul_of_nonpos_right hb.1 hy).trans h₁.2⟩

theorem corner_pair (a : ℤ) (hc : C.raw y) :
    (hull (unit (a*C.lo)) (unit (a*C.hi))).raw (a*y) := by
  rw [mul_comm (a:ℝ) y]
  apply segment hc
  · apply hull_left
    simp [raw,unit,mul_comm]
  · apply hull_right
    simp [raw,unit,mul_comm]

theorem mul_ok (hs : 0 < S) (hb : B.Has S x) (hc : C.Has S y) :
    (mul S B C).Has S (x*y) := by
  apply quotient_raw hs
  rw [show x*y*S*S = x*S*(y*S) by ring]
  exact segment hb (hull_left (corner_pair _ hc)) (hull_right (corner_pair _ hc))

/-- Addition is exact at a fixed scale. Products of coefficients are rounded
separately before addition, as in the mechanical-coordinate checker. -/
def accumulate (p : ℕ → Box) : ℕ → Box
  | 0 => unit 0
  | n+1 => add (accumulate p n) (p n)

theorem accumulate_ok {p : ℕ → Box} {q : ℕ → ℝ} (n : ℕ)
    (hp : ∀ i < n, (p i).Has S (q i)) :
    (accumulate p n).Has S (∑ i ∈ Finset.range n, q i) := by
  induction n with
  | zero => simp [accumulate,unit,Has,raw]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_ok (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))) (hp n (Nat.lt_succ_self _))

def convolution (S : ℤ) (p q : ℕ → Box) (k : ℕ) : Box :=
  accumulate (fun i => mul S (p i) (q (k-i))) (k+1)

theorem convolution_ok {p q : ℕ → Box} {a b : ℕ → ℝ} (hs : 0 < S) (k : ℕ)
    (hp : ∀ i ≤ k, (p i).Has S (a i)) (hq : ∀ i ≤ k, (q i).Has S (b i)) :
    (convolution S p q k).Has S (∑ i ∈ Finset.range (k+1), a i * b (k-i)) := by
  apply accumulate_ok
  intro i hi
  exact mul_ok hs (hp _ (Nat.le_of_lt_succ hi)) (hq _ (Nat.sub_le _ _))

theorem forcing_input :
    rational (2^160) (-7) 1000 =
      ⟨-10230511461316320427425793829013981137591527801,
       -10230511461316320427425793829013981137591527800⟩ := by decide

/-- Horner on integer intervals with exactly one outward-rounded product
per level.  The last argument is the remainder coefficient. -/
def horner (S : ℤ) (p : ℕ → Box) (T : Box) : ℕ → Box → Box
  | 0, R => add (p 0) (mul S T R)
  | n+1, R => horner S p T n (add (p (n+1)) (mul S T R))

theorem horner_ok {p : ℕ → Box} {q : ℕ → ℝ} {T R : Box} {t r : ℝ}
    (hs : 0 < S) (ht : T.Has S t) (n : ℕ) (hp : ∀ k ≤ n, (p k).Has S (q k))
    (hr : R.Has S r) : (horner S p T n R).Has S (Expr.horner q t n r) := by
  induction n generalizing R r with
  | zero => exact add_ok (hp 0 le_rfl) (mul_ok hs ht hr)
  | succ n ih =>
    exact ih (fun k hk => hp k (Nat.le_succ_of_le hk))
      (add_ok (hp _ le_rfl) (mul_ok hs ht hr))

/-- A total real specification of the constant rounding operation. Rational
inputs also support the executable construction `rational`. -/
noncomputable def point (S : ℤ) (c : ℝ) : Box := ⟨⌊c*S⌋, -⌊-(c*S)⌋⟩

theorem point_ok (S : ℤ) (c : ℝ) : (point S c).Has S c := by
  refine ⟨Int.floor_le _,?_⟩
  change c*S ≤ ((-⌊-(c*S)⌋:ℤ):ℝ)
  rw [Int.cast_neg]
  linarith only [Int.floor_le (-(c*S))]

/-- Round each constant using any certified outward enclosure. -/
def poly (S : ℤ) (R : ℝ → Box) (X V : Box) : Expr → Box
  | .pos => X
  | .vel => V
  | .const c => R c
  | .sub e f => add (poly S R X V e) (neg (poly S R X V f))
  | .mul e f => mul S (poly S R X V e) (poly S R X V f)

variable {R : ℝ → Box} {X V X₀ V₀ T : Box}

theorem poly_ok (hs : 0 < S) (hr : ∀ c, (R c).Has S c)
    (hx : X.Has S x) (hy : V.Has S y) (e : Expr) :
    (poly S R X V e).Has S (e.eval x y) := by
  induction e with
  | pos => exact hx
  | vel => exact hy
  | const c => exact hr c
  | sub e f i j =>
    rw [Expr.eval,sub_eq_add_neg]
    exact add_ok i (neg_ok j)
  | mul _ _ i j => exact mul_ok hs i j

def window (B : Box) (S : ℤ) : Set ℝ := {x | (B.lo:ℝ) < x*S ∧ x*S < (B.hi:ℝ)}
def Strict (B C : Box) : Prop := C.lo < B.lo ∧ B.hi < C.hi

theorem open_window (B : Box) (S : ℤ) : IsOpen (B.window S) := by
  have h : Continuous (fun z : ℝ => z*S) := continuous_id.mul continuous_const
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem close_window (hx : x ∈ B.window S) : B.Has S x := ⟨hx.1.le,hx.2.le⟩

theorem strict_ok (h : B.Strict C) (hx : B.Has S x) : x ∈ C.window S :=
  ⟨lt_of_lt_of_le (by exact_mod_cast h.1) hx.1, lt_of_le_of_lt hx.2 (by exact_mod_cast h.2)⟩

variable {u v : ℝ → ℝ} {A : Expr} {h t : ℝ}

/-- The two strict image comparisons are integer inequalities.  The input
boxes are checked separately to start the first-exit argument. -/
theorem guard (sol : Arc u v A.eval h) (hs : 0 < S) (hr : ∀ c, (R c).Has S c)
    (hx : X₀.Has S (u 0)) (hv : V₀.Has S (v 0))
    (sx : X₀.Strict X) (sv : V₀.Strict V) (ht : ∀ r ∈ Icc 0 h, T.Has S r)
    (gx : (add X₀ (mul S T V)).Strict X)
    (gv : (add V₀ (mul S T (poly S R X V A))).Strict V) :
    ∀ r ∈ Icc 0 h, X.Has S (u r) ∧ V.Has S (v r) := by
  have im : ∀ r ∈ Icc 0 h, ∀ a ∈ X.window S, ∀ b ∈ V.window S,
      u 0 + r*b ∈ X.window S ∧ v 0 + r*A.eval a b ∈ V.window S := by
    intro r h₁ a h₂ b h₃
    have ab := poly_ok hs hr (close_window h₂) (close_window h₃) A
    exact ⟨strict_ok gx (add_ok hx (mul_ok hs (ht r h₁) (close_window h₃))),
      strict_ok gv (add_ok hv (mul_ok hs (ht r h₁) ab))⟩
  intro r h₁
  obtain ⟨a,b⟩ := tube sol (open_window X S) (open_window V S)
    ⟨strict_ok sx hx,strict_ok sv hv⟩ im r h₁
  exact ⟨close_window a,close_window b⟩

/-- Initial boxes for the low coefficients, tube boxes for the remainder,
and any box containing the queried time (including an event bracket). -/
noncomputable def step (S : ℤ) (R : ℝ → Box) (A e : Expr) (n : ℕ) (X₀ V₀ X V T : Box) : Box :=
  horner S (fun k => poly S R X₀ V₀ (Expr.jet A e k)) T n
    (poly S R X V (Expr.jet A e (n+1)))

theorem step_ok (sol : Arc u v A.eval h) (hs : 0 < S) (hr : ∀ c, (R c).Has S c)
    (hx : X₀.Has S (u 0)) (hv : V₀.Has S (v 0))
    (tb : ∀ r ∈ Icc 0 h, X.Has S (u r) ∧ V.Has S (v r))
    (ht : t ∈ Icc 0 h) (ht' : T.Has S t) (e : Expr) (n : ℕ) :
    (step S R A e n X₀ V₀ X V T).Has S (e.eval (u t) (v t)) := by
  obtain ⟨r,h₁,he⟩ := Expr.horner_step sol e n ht
  obtain ⟨ha,hb⟩ := tb r ⟨h₁.1,h₁.2.trans ht.2⟩
  rw [he]
  exact horner_ok hs ht' n (fun k _ => poly_ok hs hr hx hv (Expr.jet A e k))
    (poly_ok hs hr ha hb (Expr.jet A e (n+1)))

end Box
end Rotor.Enclosure
