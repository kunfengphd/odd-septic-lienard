import DriftLaw

/-! Exact polynomial identities for the signed energy drift.
Regenerate the candidates with WLeadDriftGenerate.py. -/
noncomputable section
namespace Rotor.Drift.Compact

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def a (t : ℝ) := -7*(3*t-1)/8
def b (t : ℝ) := 35*(3*t-2)/48
def c (t : ℝ) := 35*(1-t)/64
def F (t x : ℝ) := t*x^7 + a t*x^5 + b t*x^3 + c t*x
def C (t : ℝ) := (343/301989888) * (189*t^3-755*t^2+1025*t-500)

def P (t x : ℝ) : ℝ :=
  ((35 + (-35)*t)*x^3 +
    ((-28) + 56*t)*x^5 +
    (-24)*t*x^7) / 96

def p (t x : ℝ) : ℝ :=
  ((105 + (-105)*t)*x^2 +
    ((-140) + 280*t)*x^4 +
    (-168)*t*x^6) / 96

theorem deriv_P (t : ℝ) (x : ℝ) :
    HasDerivAt (P t) (p t x) x := by
  have h := (((((hasDerivAt_id' x).pow 3).const_mul ((35 + (-35)*t) : ℝ)).add
    (((hasDerivAt_id' x).pow 5).const_mul (((-28) + 56*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul ((-24)*t : ℝ))).div_const 96
  convert! h using 1
  unfold p
  norm_num
  ring

def Q (t x : ℝ) : ℝ :=
  (((-735) + 882*t + (-315)*t^2) +
    (11025 + (-22050)*t + 11025*t^2)*x^4 +
    ((-24500) + 68600*t + (-44100)*t^2)*x^6 +
    (20580 + (-89180)*t + 78400*t^2)*x^8 +
    ((-6272) + 54656*t + (-73472)*t^2)*x^10 +
    ((-12992)*t + 35392*t^2)*x^12 +
    (-6912)*t^2*x^14) / 73728

def q (t x : ℝ) : ℝ :=
  ((44100 + (-88200)*t + 44100*t^2)*x^3 +
    ((-147000) + 411600*t + (-264600)*t^2)*x^5 +
    (164640 + (-713440)*t + 627200*t^2)*x^7 +
    ((-62720) + 546560*t + (-734720)*t^2)*x^9 +
    ((-155904)*t + 424704*t^2)*x^11 +
    (-96768)*t^2*x^13) / 73728

theorem deriv_Q (t : ℝ) (x : ℝ) :
    HasDerivAt (Q t) (q t x) x := by
  have h := (((((((hasDerivAt_const x (((-735) + 882*t + (-315)*t^2) : ℝ)).add
    (((hasDerivAt_id' x).pow 4).const_mul ((11025 + (-22050)*t + 11025*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (((-24500) + 68600*t + (-44100)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul ((20580 + (-89180)*t + 78400*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 10).const_mul (((-6272) + 54656*t + (-73472)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 12).const_mul (((-12992)*t + 35392*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 14).const_mul ((-6912)*t^2 : ℝ))).div_const 73728
  convert! h using 1
  unfold q
  norm_num
  ring

def S (t x : ℝ) : ℝ :=
  (((-7717500) + 15820875*t + (-11653425)*t^2 + 2917215*t^3)*x^1 +
    ((-54537000) + 119209650*t + (-88207350)*t^2 + 23112810*t^3)*x^3 +
    (884940000 + (-2698243800)*t + 2708369160*t^2 + (-904434552)*t^3)*x^5 +
    ((-2734200000) + 10739408400*t + (-13277663280)*t^2 + 5272165584*t^3)*x^7 +
    (3716160000 + (-19715875200)*t + 30916224640*t^2 + (-14916766592)*t^3)*x^9 +
    ((-2399040000) + 19159392000*t + (-40426489600)*t^2 + 24623809280*t^3)*x^11 +
    (602112000 + (-9584870400)*t + 30500736000*t^2 + (-24970337280)*t^3)*x^13 +
    (1949337600*t + (-12437125120)*t^2 + 15372019712*t^3)*x^15 +
    (2127462400*t^2 + (-5285740544)*t^3)*x^17 +
    780337152*t^3*x^19) / 13589544960

def s (t x : ℝ) : ℝ :=
  (((-7717500) + 15820875*t + (-11653425)*t^2 + 2917215*t^3) +
    ((-163611000) + 357628950*t + (-264622050)*t^2 + 69338430*t^3)*x^2 +
    (4424700000 + (-13491219000)*t + 13541845800*t^2 + (-4522172760)*t^3)*x^4 +
    ((-19139400000) + 75175858800*t + (-92943642960)*t^2 + 36905159088*t^3)*x^6 +
    (33445440000 + (-177442876800)*t + 278246021760*t^2 + (-134250899328)*t^3)*x^8 +
    ((-26389440000) + 210753312000*t + (-444691385600)*t^2 + 270861902080*t^3)*x^10 +
    (7827456000 + (-124603315200)*t + 396509568000*t^2 + (-324614384640)*t^3)*x^12 +
    (29240064000*t + (-186556876800)*t^2 + 230580295680*t^3)*x^14 +
    (36166860800*t^2 + (-89857589248)*t^3)*x^16 +
    14826405888*t^3*x^18) / 13589544960

theorem deriv_S (t : ℝ) (x : ℝ) :
    HasDerivAt (S t) (s t x) x := by
  have h := ((((((((((((hasDerivAt_id' x).pow 1).const_mul (((-7717500) + 15820875*t + (-11653425)*t^2 + 2917215*t^3) : ℝ)).add
    (((hasDerivAt_id' x).pow 3).const_mul (((-54537000) + 119209650*t + (-88207350)*t^2 + 23112810*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul ((884940000 + (-2698243800)*t + 2708369160*t^2 + (-904434552)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (((-2734200000) + 10739408400*t + (-13277663280)*t^2 + 5272165584*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul ((3716160000 + (-19715875200)*t + 30916224640*t^2 + (-14916766592)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 11).const_mul (((-2399040000) + 19159392000*t + (-40426489600)*t^2 + 24623809280*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 13).const_mul ((602112000 + (-9584870400)*t + 30500736000*t^2 + (-24970337280)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 15).const_mul ((1949337600*t + (-12437125120)*t^2 + 15372019712*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 17).const_mul ((2127462400*t^2 + (-5285740544)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 19).const_mul (780337152*t^3 : ℝ))).div_const 13589544960
  convert! h using 1
  unfold s
  norm_num
  ring

theorem direct (t : ℝ) : Law (F t) (C t) (P t) (Q t) (S t) (p t) (q t) (s t) := by
  refine ⟨?_,?_,?_,?_,deriv_P t,deriv_Q t,deriv_S t,?_,?_,?_,?_,?_,?_⟩
  · unfold F; fun_prop
  · unfold p; fun_prop
  · unfold q; fun_prop
  · unfold s; fun_prop
  · intro x; unfold p P F a b c; ring
  · intro x; unfold q p F P a b c; ring
  · intro x; unfold s S F q p Q C a b c; ring
  · unfold F P Q a b c; ring
  · unfold P; ring
  · unfold S; ring

theorem law (t : ℝ) : ∃ P Q S p q s, Law (F t) (C t) P Q S p q s :=
  ⟨_,_,_,_,_,_,direct t⟩

end Rotor.Drift.Compact
end
