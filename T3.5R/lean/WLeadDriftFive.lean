import DriftLaw

/-! Exact polynomial identities for the signed energy drift.
Regenerate the candidates with WLeadDriftGenerate.py. -/
noncomputable section
namespace Rotor.Drift.Fifth

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def F (x : ℝ) := x^5 - 5/3*x^3 + 5/8*x
def C : ℝ := -125/147456

def P (x : ℝ) : ℝ :=
  (5*x^3 +
    (-4)*x^5) / 12

def p (x : ℝ) : ℝ :=
  (15*x^2 +
    (-20)*x^4) / 12

theorem deriv_P (x : ℝ) :
    HasDerivAt (P ) (p x) x := by
  have h := ((((hasDerivAt_id' x).pow 3).const_mul (5 : ℝ)).add
    (((hasDerivAt_id' x).pow 5).const_mul ((-4) : ℝ))).div_const 12
  convert! h using 1
  unfold p
  norm_num
  ring

def Q (x : ℝ) : ℝ :=
  ((-15) +
    225*x^4 +
    (-500)*x^6 +
    420*x^8 +
    (-128)*x^10) / 1152

def q (x : ℝ) : ℝ :=
  (900*x^3 +
    (-3000)*x^5 +
    3360*x^7 +
    (-1280)*x^9) / 1152

theorem deriv_Q (x : ℝ) :
    HasDerivAt (Q ) (q x) x := by
  have h := (((((hasDerivAt_const x ((-15) : ℝ)).add
    (((hasDerivAt_id' x).pow 4).const_mul (225 : ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul ((-500) : ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul (420 : ℝ))).add
    (((hasDerivAt_id' x).pow 10).const_mul ((-128) : ℝ))).div_const 1152
  convert! h using 1
  unfold q
  norm_num
  ring

def S (x : ℝ) : ℝ :=
  ((-2625)*x^1 +
    (-18550)*x^3 +
    301000*x^5 +
    (-930000)*x^7 +
    1264000*x^9 +
    (-816000)*x^11 +
    204800*x^13) / 3096576

def s (x : ℝ) : ℝ :=
  ((-2625) +
    (-55650)*x^2 +
    1505000*x^4 +
    (-6510000)*x^6 +
    11376000*x^8 +
    (-8976000)*x^10 +
    2662400*x^12) / 3096576

theorem deriv_S (x : ℝ) :
    HasDerivAt (S ) (s x) x := by
  have h := (((((((((hasDerivAt_id' x).pow 1).const_mul ((-2625) : ℝ)).add
    (((hasDerivAt_id' x).pow 3).const_mul ((-18550) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (301000 : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul ((-930000) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul (1264000 : ℝ))).add
    (((hasDerivAt_id' x).pow 11).const_mul ((-816000) : ℝ))).add
    (((hasDerivAt_id' x).pow 13).const_mul (204800 : ℝ))).div_const 3096576
  convert! h using 1
  unfold s
  norm_num
  ring

theorem direct : Law F C P Q S p q s := by
  refine ⟨?_,?_,?_,?_,deriv_P,deriv_Q,deriv_S,?_,?_,?_,?_,?_,?_⟩
  · unfold F; fun_prop
  · unfold p; fun_prop
  · unfold q; fun_prop
  · unfold s; fun_prop
  · intro x; unfold p P F; ring
  · intro x; unfold q p F P; ring
  · intro x; unfold s S F q p Q C; ring
  · unfold F P Q; ring
  · unfold P; ring
  · unfold S; ring

theorem law : ∃ P Q S p q s, Law F C P Q S p q s :=
  ⟨_,_,_,_,_,_,direct⟩

end Rotor.Drift.Fifth
end
