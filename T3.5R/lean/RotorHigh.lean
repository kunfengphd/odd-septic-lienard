import RotorLow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! High response in a finite observation interval. The comparisons include
a one-step return to the opposite side. Flight times and lower gaps are derived. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s t T : ℝ}

theorem travel (hst : s ≤ t) (hx : AbsolutelyContinuousOnInterval x s t)
    (dx : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (v z) z) (hv : ∀ z ∈ Icc s t, v z ≤ 3) :
    x t - x s ≤ 3*(t-s) := by
  have hi : AbsolutelyContinuousOnInterval (fun z : ℝ => z) s t :=
    contDiffOn_id.absolutelyContinuousOnInterval
  let R := fun z => x z - 3*z
  have hr : AbsolutelyContinuousOnInterval R s t := hx.sub (hi.const_mul 3)
  have hh : R t ≤ R s := by
    apply Strip.barrier hst hr le_rfl
    filter_upwards [dx] with z hz hzt _
    have hd : HasDerivAt R (v z-3*1) z := (hz hzt).sub ((hasDerivAt_id' z).const_mul 3)
    rw [hd.deriv]
    linarith [hv z hzt]
  dsimp [R] at hh
  linarith

theorem Leg.gap (L : Leg x v s t) (h : System a b c x v w y f₁ f₂ s t)
    (sep : 4 ≤ |x t-x s|) : s+1 ≤ t := by
  have dx : ∀ᵐ z, z ∈ Icc s t → HasDerivAt x (v z) z := by
    filter_upwards [h.dyn] with z hz hzt
    exact (hz hzt).1
  have dx' : ∀ᵐ z, z ∈ Icc s t → HasDerivAt (-x) (-v z) z := by
    filter_upwards [dx] with z hz hzt
    exact (hz hzt).neg
  have a₁ := travel h.ord h.acX dx (fun z hz => (abs_le.mp (L.rect z hz).2.1).2)
  have a₂ := travel (v := fun z => -v z) h.ord h.acX.neg dx'
    (fun z hz => by linarith [(abs_le.mp (L.rect z hz).2.1).1])
  simp only [Pi.neg_apply] at a₂
  rcases le_abs.mp sep with h₁ | h₂ <;> linarith

def Large (x v : ℝ → ℝ) (t : ℝ) (r : ℤ) : Prop :=
  v t = 0 ∧ |x t| ≤ 2.2 ∧ -(100000000 * |x t|) ≤ (r:ℝ)

theorem Large.mono {r q : ℤ} (h : Large x v t r) (hr : r < q) :
    Large x v t q := ⟨h.1,h.2.1,h.2.2.trans (by exact_mod_cast hr.le)⟩

def Opposite (x : ℝ → ℝ) (s t : ℝ) :=
  (x s ≤ 0 ∧ 0 ≤ x t) ∨ (0 ≤ x s ∧ x t ≤ 0)

theorem separated (hs : Large x v s (-210000000)) (ht : Large x v t (-210000000))
    (ho : Opposite x s t) : 4 ≤ |x t-x s| := by
  have h₁ := hs.2.2
  have h₂ := ht.2.2
  norm_num at h₁ h₂
  rcases ho with ⟨a₁,a₂⟩ | ⟨a₁,a₂⟩
  · rw [abs_of_nonpos a₁] at h₁
    rw [abs_of_nonneg a₂] at h₂
    linarith [le_abs_self (x t-x s)]
  · rw [abs_of_nonneg a₁] at h₁
    rw [abs_of_nonpos a₂] at h₂
    linarith [neg_le_abs (x t-x s)]

def Lower (x v : ℝ → ℝ) (T : ℝ) (row : Arc) : Prop :=
  ∀ s, 0 ≤ s → s+35.2 ≤ T → Large x v s row.src →
    ∃ t, t ≤ T ∧ Leg x v s t ∧ Opposite x s t ∧ Large x v t row.hi

def Attained (x v w y : ℝ → ℝ) (T : ℝ) (n : ℕ) (r : ℤ) : Prop :=
  T < 35.2 * (n:ℝ) ∨ ∃ s, 0 ≤ s ∧ s ≤ T ∧ s ≤ 35.2*(n:ℝ) ∧
    auxE (w s) (y s) ≤ 0.0784 ∧ Large x v s r

theorem lower_step (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    {row : Arc} (cmp : Lower x v T row) : OneStep (Attained x v w y T) row := by
  intro n hn
  by_cases he : T < 35.2 * ((n+1:ℕ):ℝ)
  · exact Or.inl he
  push Not at he
  rw [Nat.cast_add,Nat.cast_one] at he
  rcases hn with ht | ⟨s,hs,hsT,hsn,haux,hend⟩
  · linarith
  right
  rw [Nat.cast_add,Nat.cast_one]
  obtain ⟨t,htT,L,_,hstop⟩ := cmp s hs (by linarith) hend
  obtain ⟨dt,ht⟩ := L.duration p (h.restrict hs L.ord htT) haux
  exact ⟨t,hs.trans L.ord,htT,by linarith,ht,hstop⟩

theorem large_window (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hold : Lower x v T lowerA40.hold)
    {z : ℝ} (hz : z+35.2 ≤ T)
    (s₀ : 0 ≤ s) (s₁ : s ≤ z+35.2) (aux : auxE (w s) (y s) ≤ 0.0784)
    (start : Large x v s (-210000000)) :
    ∃ t ∈ Icc z (z+35.2), v t = 0 ∧ 42 ≤ |20*x t| ∧ |20*x t| ≤ 44 := by
  have run (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ z+35.2) (left : z ≤ u+(n:ℝ))
      (e : auxE (w u) (y u) ≤ 0.0784) (here : Large x v u (-210000000)) :
      ∃ t ∈ Icc z (z+35.2), Large x v t (-210000000) := by
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero] at left
      exact ⟨u,⟨by linarith,hu'⟩,here⟩
    | succ n ih =>
      rcases le_total z u with done | next
      · exact ⟨u,⟨done,hu'⟩,here⟩
      have hsrc : lowerA40.hold.src = -210000000 := by rfl
      have hhi : lowerA40.hold.hi < -210000000 := by decide +kernel
      obtain ⟨t,tT,L,hop,ok⟩ := hold u hu (by linarith) (by rw [hsrc]; exact here)
      have there := ok.mono hhi
      have H := h.restrict hu L.ord tT
      have gap := L.gap H (separated here there hop)
      obtain ⟨dur,et⟩ := L.duration p H e
      rw [Nat.cast_succ] at left
      exact ih t (hu.trans L.ord) (by linarith) (by linarith) et there
  obtain ⟨n,hn⟩ := exists_nat_gt (z-s)
  obtain ⟨t,ht,hv,hx,hx'⟩ := run n s s₀ s₁ (by linarith) aux start
  norm_num at hx'
  refine ⟨t,ht,hv,?_⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 20)]
  constructor <;> linarith

/-- A at high input. All windows in this statement lie within the given solution. -/
theorem high_A (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ s, s ≤ T ∧ Leg x v 0 s ∧ Large x v s (-188000000))
    (cmp : ∀ row ∈ lowerA40.steps, Lower x v T row)
    (hold : Lower x v T lowerA40.hold)
    {z : ℝ} (hz : 528 ≤ z) (ht : z+35.2 ≤ T) :
    ∃ t ∈ Icc z (z+35.2), v t = 0 ∧ 42 ≤ |20*x t| ∧ |20*x t| ≤ 44 := by
  obtain ⟨s,hsT,L,hend⟩ := initial
  obtain ⟨ds,hs⟩ := L.duration p (h.restrict le_rfl L.ord hsT) (by norm_num [auxE,hw,hy])
  have init : Attained x v w y T 1 (-188000000) :=
    Or.inr ⟨s,L.ord,hsT,by rw [Nat.cast_one]; linarith,hs,hend⟩
  have weak : ∀ n r q, r < q → Attained x v w y T n r → Attained x v w y T n q := by
    rintro n r q hr (u | ⟨t,ht₀,h₁,h₂,h₃,h₄⟩)
    · exact Or.inl u
    exact Or.inr ⟨t,ht₀,h₁,h₂,h₃,h₄.mono hr⟩
  have l := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp lowerA40_checked).1).1
  have final := advance weak l (fun row hr => lower_step p h (cmp row hr)) init
  have e : 35.2*((1+lowerA40.steps.length:ℕ):ℝ) = 528 := by
    rw [show lowerA40.steps.length = 14 by rfl]; norm_num
  obtain ⟨u,hu,_,hut,aux,last⟩ := Or.resolve_left final (by linarith)
  exact large_window p h hold ht hu (by linarith) aux last

end Rotor.Trap
end
