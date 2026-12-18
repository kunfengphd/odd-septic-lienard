import AnalyticPicard
import Shape
import SchwarzJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Bridge from the polynomial in the analytic flow to the shape hypothesis
of Appendix D. The hypothesis is on the third derivative of T, without
coefficient-wise signs. The list may include repeated powers. -/
open scoped ContDiff
noncomputable section
namespace Rotor.OddJet
open Rotor.AnalyticFlow T35.Shape

def T : Tail → ℝ → ℝ
  | [], _ => 0
  | (j,d)::l, z => d*(2*(j:ℝ)+1)*z^j + T l z

def P (l : Tail) (a b c z : ℝ) := T l z + 5*a*z^2 + 3*b*z + c
def P₁ (l : Tail) (a b z : ℝ) := deriv (T l) z + 10*a*z + 3*b
def P₂ (l : Tail) (a z : ℝ) := deriv (deriv (T l)) z + 10*a
def P₃ (l : Tail) := deriv (deriv (deriv (T l)))

theorem high_derivative (l : Tail) (x : ℝ) :
    HasDerivAt (high l) (T l (x^2)) x := by
  induction l with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have H := ((((hasDerivAt_id' x).pow (2*j+1)).const_mul d).add ih)
    convert H using 1 <;> first | rfl | (simp only
      [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,pow_mul]; ring)

theorem friction_derivative (l : Tail) (ε a b c x : ℝ) :
    HasDerivAt (friction l (ε,a,b,c)) (ε * P l a b c (x^2)) x := by
  have ht := high_derivative l x
  have h := hasDerivAt_id' x
  have hn := (((ht.add ((h.pow 5).const_mul a)).add
    ((h.pow 3).const_mul b)).add (h.const_mul c)).const_mul ε
  convert hn using 1 <;> first | rfl | (simp only [P,Nat.cast_ofNat,Nat.reduceSub]; ring)

theorem smooth_T (l : Tail) : ContDiff ℝ ∞ (T l) := by
  induction l with
  | nil => exact contDiff_const
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    exact (contDiff_const.mul (contDiff_id.pow _)).add ih

theorem profile_jet (l : Tail) (a b c : ℝ)
    (h : ∀ z > 0, 0 ≤ P₃ l z) :
    Jet (P l a b c) (P₁ l a b) (P₂ l a) (P₃ l) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp (smooth_T l)
  obtain ⟨hd₁,hc₁⟩ := contDiff_infty_iff_deriv.mp hc
  have hd₂ := (contDiff_infty_iff_deriv.mp hc₁).1
  refine ⟨?_,?_,?_,h⟩
  · intro z _
    have hz := hasDerivAt_id' z
    have H := ((((hd z).hasDerivAt.add ((hz.pow 2).const_mul (5*a))).add
      (hz.const_mul (3*b))).add_const c)
    convert H using 1 <;> first | rfl | (simp only [P₁,Nat.cast_ofNat,Nat.reduceSub]; ring)
  · intro z _
    have hz := hasDerivAt_id' z
    have H := (((hd₁ z).hasDerivAt.add (hz.const_mul (10*a))).add_const (3*b))
    convert H using 1 <;> first | rfl | simp only [P₂,mul_one]
  · intro z _
    exact (hd₂ z).hasDerivAt.add_const (10*a)

/-- The mixed-sign example of degree eleven in Appendix D. -/
def exampleTail : Tail := [(5,1/11),(4,-5/9),(3,10/7)]

theorem mixed_T (z : ℝ) : T exampleTail z = z^5 - 5*z^4 + 10*z^3 := by
  norm_num [T,exampleTail]
  ring

theorem mixed_third (z : ℝ) : P₃ exampleTail z = 60*(z-1)^2 := by
  have h : T exampleTail = (fun x : ℝ => x^5 - 5*x^4 + 10*x^3) := funext mixed_T
  have h₁ : deriv (T exampleTail) = fun x => 5*x^4 - 20*x^3 + 30*x^2 := by
    rw [h]
    funext x
    have hx := hasDerivAt_id' x
    have hd := ((hx.pow 5).sub ((hx.pow 4).const_mul 5)).add ((hx.pow 3).const_mul 10)
    exact hd.deriv.trans (by norm_num; ring)
  have h₂ : deriv (deriv (T exampleTail)) = fun x => 20*x^3 - 60*x^2 + 60*x := by
    rw [h₁]
    funext x
    have hx := hasDerivAt_id' x
    have hd := (((hx.pow 4).const_mul 5).sub ((hx.pow 3).const_mul 20)).add
      ((hx.pow 2).const_mul 30)
    exact hd.deriv.trans (by norm_num; ring)
  unfold P₃
  rw [h₂]
  have hz := hasDerivAt_id' z
  have hd := (((hz.pow 3).const_mul 20).sub ((hz.pow 2).const_mul 60)).add (hz.const_mul 60)
  exact hd.deriv.trans (by norm_num; ring)

theorem example_jet (a b c : ℝ) :
    Jet (P exampleTail a b c) (P₁ exampleTail a b) (P₂ exampleTail a) (P₃ exampleTail) :=
  profile_jet _ _ _ _ (fun z _ => by rw [mixed_third]; positivity)


open Set Septic T35.SchwarzGlobal T35.SchwarzJet

def heightLaw (l : Tail) (ε a b c h : ℝ) :=
  friction l (ε,a,b,c) (Real.sqrt (2*h))

theorem height_derivative (l : Tail) (ε a b c : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (heightLaw l ε a b c) (k ε (P l a b c) h) h := by
  have hd := (friction_derivative l ε a b c (Real.sqrt (2*h))).comp h (sqrt_twice hh)
  rw [Real.sq_sqrt (mul_pos two_pos hh).le] at hd
  unfold k
  rw [← mul_one_div]
  exact hd

theorem height_continuous (l : Tail) (ε a b c : ℝ) :
    Continuous (heightLaw l ε a b c) := by
  have hf : Continuous (friction l (ε,a,b,c)) := by
    have hh := (smooth_high l 1).continuous
    exact continuous_const.mul (((hh.add (continuous_const.mul (continuous_id.pow 5))).add
      (continuous_const.mul (continuous_id.pow 3))).add (continuous_const.mul continuous_id))
  exact hf.comp (continuous_const.mul continuous_id).sqrt

theorem height_zero (l : Tail) (ε a b c : ℝ) : heightLaw l ε a b c 0 = 0 := by
  have h : high l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons jd l ih =>
      rcases jd with ⟨j,d⟩
      simp [high,ih]
  simp [heightLaw,friction,h]

/-- Three crossing regime, for the coefficients of the original vector field.
The geometric hypotheses on the axis and the transport laws are explicit. -/
theorem total_three {l : Tail} {ε a b c u v z w : ℝ} {I : Set ℝ} {X Y D : ℝ → ℝ}
    (h : ∀ r > 0, 0 ≤ P₃ l r) (hε : 0 < ε)
    (hu : 0 < u) (huv : u < v) (hvw : v < w) (hwz : w < z)
    (h₁ : P l a b c u = 0) (h₂ : P l a b c v = 0) (h₃ : P l a b c z = 0)
    (h₄ : P l a b c w < 0) (he : 0 ≤ heightLaw l ε a b c (v/2))
    (A : Axis I X Y D (v/2))
    (S : ∀ t ∈ I, v/2 < t →
      Transport (v/2) t (heightLaw l ε a b c) (k ε (P l a b c))
        (k₁ ε (P l a b c) (P₁ l a b)) (k₂ ε (P l a b c) (P₁ l a b) (P₂ l a))
        (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t)) :
    (marks D I).encard ≤ 3 := by
  have hc : Continuous (P l a b c) :=
    ((((smooth_T l).continuous.add (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const)
  exact T35.SchwarzJet.total (profile_jet l a b c h) hc hε hu huv hvw hwz h₁ h₂ h₃ h₄
    (height_continuous l ε a b c).continuousOn
    (fun _ hx => height_derivative l ε a b c hx.1) (by rw [height_zero]; exact he) A S

end Rotor.OddJet
end
