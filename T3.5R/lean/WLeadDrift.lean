import DriftLaw

/-! Exact polynomial identities for the signed energy drift.
Regenerate the candidates with WLeadDriftGenerate.py. -/
noncomputable section
namespace Rotor.Drift.Seventh

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def a (t : ℝ) := -7*(2+t)/8
def b (t : ℝ) := 35*(1+2*t)/48
def c (t : ℝ) := -35*t/64
def F (t x : ℝ) := x^7 + a t*x^5 + b t*x^3 + c t*x
def C (t : ℝ) := (343/301989888) * (500*t^3-475*t^2+205*t-41)

def P (t x : ℝ) : ℝ :=
  ((-35)*t*x^3 +
    (28 + 28*t)*x^5 +
    (-24)*x^7) / 96

def p (t x : ℝ) : ℝ :=
  ((-105)*t*x^2 +
    (140 + 140*t)*x^4 +
    (-168)*x^6) / 96

theorem deriv_P (t : ℝ) (x : ℝ) :
    HasDerivAt (P t) (p t x) x := by
  have h := (((((hasDerivAt_id' x).pow 3).const_mul ((-35)*t : ℝ)).add
    (((hasDerivAt_id' x).pow 5).const_mul ((28 + 28*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul ((-24) : ℝ))).div_const 96
  convert! h using 1
  unfold p
  norm_num
  ring

def Q (t x : ℝ) : ℝ :=
  (((-168) + 588*t + (-735)*t^2) +
    11025*t^2*x^4 +
    ((-19600)*t + (-24500)*t^2)*x^6 +
    (9800 + 48020*t + 20580*t^2)*x^8 +
    ((-25088) + (-42112)*t + (-6272)*t^2)*x^10 +
    (22400 + 12992*t)*x^12 +
    (-6912)*x^14) / 73728

def q (t x : ℝ) : ℝ :=
  (44100*t^2*x^3 +
    ((-117600)*t + (-147000)*t^2)*x^5 +
    (78400 + 384160*t + 164640*t^2)*x^7 +
    ((-250880) + (-421120)*t + (-62720)*t^2)*x^9 +
    (268800 + 155904*t)*x^11 +
    (-96768)*x^13) / 73728

theorem deriv_Q (t : ℝ) (x : ℝ) :
    HasDerivAt (Q t) (q t x) x := by
  have h := (((((((hasDerivAt_const x (((-168) + 588*t + (-735)*t^2) : ℝ)).add
    (((hasDerivAt_id' x).pow 4).const_mul (11025*t^2 : ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (((-19600)*t + (-24500)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul ((9800 + 48020*t + 20580*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 10).const_mul (((-25088) + (-42112)*t + (-6272)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 12).const_mul ((22400 + 12992*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 14).const_mul ((-6912) : ℝ))).div_const 73728
  convert! h using 1
  unfold q
  norm_num
  ring

def S (t x : ℝ) : ℝ :=
  (((-632835) + 3164175*t + (-7331625)*t^2 + 7717500*t^3)*x^1 +
    ((-421890) + 13399050*t + (-44401350)*t^2 + 54537000*t^3)*x^3 +
    ((-9369192) + 33298440*t + (-43423800)*t^2 + (-884940000)*t^3)*x^5 +
    ((-289296) + 1446480*t + 2536808400*t^2 + 2734200000*t^3)*x^7 +
    ((-257152) + (-2632954240)*t + (-8567395200)*t^2 + (-3716160000)*t^3)*x^9 +
    (957671680 + 9304825600*t + 11962272000*t^2 + 2399040000*t^3)*x^11 +
    ((-3452359680) + (-13137331200)*t + (-7778534400)*t^2 + (-602112000)*t^3)*x^13 +
    (4884232192 + 8538449920*t + 1949337600*t^2)*x^15 +
    ((-3158278144) + (-2127462400)*t)*x^17 +
    780337152*x^19) / 13589544960

def s (t x : ℝ) : ℝ :=
  (((-632835) + 3164175*t + (-7331625)*t^2 + 7717500*t^3) +
    ((-1265670) + 40197150*t + (-133204050)*t^2 + 163611000*t^3)*x^2 +
    ((-46845960) + 166492200*t + (-217119000)*t^2 + (-4424700000)*t^3)*x^4 +
    ((-2025072) + 10125360*t + 17757658800*t^2 + 19139400000*t^3)*x^6 +
    ((-2314368) + (-23696588160)*t + (-77106556800)*t^2 + (-33445440000)*t^3)*x^8 +
    (10534388480 + 102353081600*t + 131584992000*t^2 + 26389440000*t^3)*x^10 +
    ((-44880675840) + (-170785305600)*t + (-101120947200)*t^2 + (-7827456000)*t^3)*x^12 +
    (73263482880 + 128076748800*t + 29240064000*t^2)*x^14 +
    ((-53690728448) + (-36166860800)*t)*x^16 +
    14826405888*x^18) / 13589544960

theorem deriv_S (t : ℝ) (x : ℝ) :
    HasDerivAt (S t) (s t x) x := by
  have h := ((((((((((((hasDerivAt_id' x).pow 1).const_mul (((-632835) + 3164175*t + (-7331625)*t^2 + 7717500*t^3) : ℝ)).add
    (((hasDerivAt_id' x).pow 3).const_mul (((-421890) + 13399050*t + (-44401350)*t^2 + 54537000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (((-9369192) + 33298440*t + (-43423800)*t^2 + (-884940000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (((-289296) + 1446480*t + 2536808400*t^2 + 2734200000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul (((-257152) + (-2632954240)*t + (-8567395200)*t^2 + (-3716160000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 11).const_mul ((957671680 + 9304825600*t + 11962272000*t^2 + 2399040000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 13).const_mul (((-3452359680) + (-13137331200)*t + (-7778534400)*t^2 + (-602112000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 15).const_mul ((4884232192 + 8538449920*t + 1949337600*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 17).const_mul (((-3158278144) + (-2127462400)*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 19).const_mul (780337152 : ℝ))).div_const 13589544960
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

end Rotor.Drift.Seventh
end
