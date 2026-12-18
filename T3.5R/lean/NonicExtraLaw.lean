import DriftLaw

/-! Triangular polynomial elimination at the ninth-degree critical ray.
The identities and derivatives of the certificate are checked in Lean. -/
noncomputable section
namespace Rotor.Drift.Ninth

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def F (x : ℝ) := x^9 - 189/80*x^5 + 21/16*x^3
def C : ℝ := -3692871/6710886400

def P (x : ℝ) : ℝ :=
  (21*x^5 +
    (-9)*x^7 +
    (-8)*x^9) / 40

def p (x : ℝ) : ℝ :=
  (105*x^4 +
    (-63)*x^6 +
    (-72)*x^8) / 40

theorem deriv_P (x : ℝ) :
    HasDerivAt (P ) (p x) x := by
  have h := (((((hasDerivAt_id' x).pow 5).const_mul (21 : ℝ)).add
    (((hasDerivAt_id' x).pow 7).const_mul ((-9) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul ((-8) : ℝ))).div_const 40
  convert! h using 1
  unfold p
  norm_num
  ring

def Q (x : ℝ) : ℝ :=
  ((-315) +
    11025*x^8 +
    (-17640)*x^10 +
    (-126)*x^12 +
    10536*x^14 +
    (-1368)*x^16 +
    (-2048)*x^18) / 25600

def q (x : ℝ) : ℝ :=
  (88200*x^7 +
    (-176400)*x^9 +
    (-1512)*x^11 +
    147504*x^13 +
    (-21888)*x^15 +
    (-36864)*x^17) / 25600

theorem deriv_Q (x : ℝ) :
    HasDerivAt (Q ) (q x) x := by
  have h := (((((((hasDerivAt_const x ((-315) : ℝ)).add
    (((hasDerivAt_id' x).pow 8).const_mul (11025 : ℝ))).add
    (((hasDerivAt_id' x).pow 10).const_mul ((-17640) : ℝ))).add
    (((hasDerivAt_id' x).pow 12).const_mul ((-126) : ℝ))).add
    (((hasDerivAt_id' x).pow 14).const_mul (10536 : ℝ))).add
    (((hasDerivAt_id' x).pow 16).const_mul ((-1368) : ℝ))).add
    (((hasDerivAt_id' x).pow 18).const_mul ((-2048) : ℝ))).div_const 25600
  convert! h using 1
  unfold q
  norm_num
  ring

def S (x : ℝ) : ℝ :=
  ((-2640402765)*x^1 +
    (-1760268510)*x^3 +
    (-32404940568)*x^5 +
    (-14491352304)*x^7 +
    (-1072925568)*x^9 +
    1971543525120*x^11 +
    (-4105257016320)*x^13 +
    555496704000*x^15 +
    3753043918848*x^17 +
    (-1317729337344)*x^19 +
    (-1416922398720)*x^21 +
    375658905600*x^23 +
    239175991296*x^25) / 4798283776000

def s (x : ℝ) : ℝ :=
  ((-2640402765) +
    (-5280805530)*x^2 +
    (-162024702840)*x^4 +
    (-101439466128)*x^6 +
    (-9656330112)*x^8 +
    21686978776320*x^10 +
    (-53368341212160)*x^12 +
    8332450560000*x^14 +
    63801746620416*x^16 +
    (-25036857409536)*x^18 +
    (-29755370373120)*x^20 +
    8640154828800*x^22 +
    5979399782400*x^24) / 4798283776000

theorem deriv_S (x : ℝ) :
    HasDerivAt (S ) (s x) x := by
  have h := (((((((((((((((hasDerivAt_id' x).pow 1).const_mul ((-2640402765) : ℝ)).add
    (((hasDerivAt_id' x).pow 3).const_mul ((-1760268510) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul ((-32404940568) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul ((-14491352304) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul ((-1072925568) : ℝ))).add
    (((hasDerivAt_id' x).pow 11).const_mul (1971543525120 : ℝ))).add
    (((hasDerivAt_id' x).pow 13).const_mul ((-4105257016320) : ℝ))).add
    (((hasDerivAt_id' x).pow 15).const_mul (555496704000 : ℝ))).add
    (((hasDerivAt_id' x).pow 17).const_mul (3753043918848 : ℝ))).add
    (((hasDerivAt_id' x).pow 19).const_mul ((-1317729337344) : ℝ))).add
    (((hasDerivAt_id' x).pow 21).const_mul ((-1416922398720) : ℝ))).add
    (((hasDerivAt_id' x).pow 23).const_mul (375658905600 : ℝ))).add
    (((hasDerivAt_id' x).pow 25).const_mul (239175991296 : ℝ))).div_const 4798283776000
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

end Rotor.Drift.Ninth
end
