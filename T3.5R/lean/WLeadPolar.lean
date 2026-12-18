import WLeadDrift

/-! Exact polynomial identities for the polar recurrence in Section 12.
The final polynomial S is a periodic primitive certificate.
Regenerate with WLeadPolarGenerate.py. -/
noncomputable section
namespace Rotor.Drift.Polar

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def D (t x : ℝ) : ℝ :=
  ((35 + 70*t) +
    ((-280) + (-140)*t)*x^1 +
    336*x^2) / 16

def d (t x : ℝ) : ℝ :=
  (((-280) + (-140)*t) +
    672*x^1) / 16

theorem deriv_D (t : ℝ) (x : ℝ) :
    HasDerivAt (D t) (d t x) x := by
  have h := (((hasDerivAt_const x ((35 + 70*t) : ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (((-280) + (-140)*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (336 : ℝ))).div_const 16
  convert! h using 1
  unfold d
  norm_num
  ring

def P (t x : ℝ) : ℝ :=
  ((-105)*t +
    (140 + 245*t)*x^1 +
    ((-308) + (-140)*t)*x^2 +
    168*x^3) / 192

def p (t x : ℝ) : ℝ :=
  ((140 + 245*t) +
    ((-616) + (-280)*t)*x^1 +
    504*x^2) / 192

theorem deriv_P (t : ℝ) (x : ℝ) :
    HasDerivAt (P t) (p t x) x := by
  have h := ((((hasDerivAt_const x ((-105)*t : ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul ((140 + 245*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (((-308) + (-140)*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (168 : ℝ))).div_const 192
  convert! h using 1
  unfold p
  norm_num
  ring

def Q (t x : ℝ) : ℝ :=
  ((168 + (-588)*t + 735*t^2) +
    44100*t^2*x^1 +
    ((-235200)*t + (-488775)*t^2)*x^2 +
    (235200 + 1912960*t + 1614550*t^2)*x^3 +
    ((-1664040) + (-5524260)*t + (-2374050)*t^2)*x^4 +
    (4417056 + 7477008*t + 1634640*t^2)*x^5 +
    ((-5630688) + (-4852960)*t + (-431200)*t^2)*x^6 +
    (3489024 + 1223040*t)*x^7 +
    (-846720)*x^8) / 147456

def q (t x : ℝ) : ℝ :=
  (44100*t^2 +
    ((-470400)*t + (-977550)*t^2)*x^1 +
    (705600 + 5738880*t + 4843650*t^2)*x^2 +
    ((-6656160) + (-22097040)*t + (-9496200)*t^2)*x^3 +
    (22085280 + 37385040*t + 8173200*t^2)*x^4 +
    ((-33784128) + (-29117760)*t + (-2587200)*t^2)*x^5 +
    (24423168 + 8561280*t)*x^6 +
    (-6773760)*x^7) / 147456

theorem deriv_Q (t : ℝ) (x : ℝ) :
    HasDerivAt (Q t) (q t x) x := by
  have h := (((((((((hasDerivAt_const x ((168 + (-588)*t + 735*t^2) : ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (44100*t^2 : ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (((-235200)*t + (-488775)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul ((235200 + 1912960*t + 1614550*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (((-1664040) + (-5524260)*t + (-2374050)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul ((4417056 + 7477008*t + 1634640*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (((-5630688) + (-4852960)*t + (-431200)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul ((3489024 + 1223040*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul ((-846720) : ℝ))).div_const 147456
  convert! h using 1
  unfold q
  norm_num
  ring

def S (t x : ℝ) : ℝ :=
  (((-632835) + (-13770225)*t + 51938775*t^2 + (-66370500)*t^3) +
    (67315710 + (-105141750)*t + (-162942150)*t^2 + (-3872127000)*t^3)*x^1 +
    ((-257740392) + 789701640*t + 58535488200*t^2 + 119014140000*t^3)*x^2 +
    (189375984 + (-166619502000)*t + (-979237854000)*t^2 + (-848660400000)*t^3)*x^3 +
    (126443262848 + 2194520773760*t + 5601375964800*t^2 + 2711362080000*t^3)*x^4 +
    ((-1462362648320) + (-11008917651200)*t + (-15763572518400)*t^2 + (-4619918352000)*t^3)*x^5 +
    (6702427038720 + 28373669990400*t + 24638948006400*t^2 + 4376780352000*t^3)*x^6 +
    ((-16161446647808) + (-41552046663680)*t + (-21888980198400)*t^2 + (-2182467840000)*t^3)*x^7 +
    (22462910898176 + 35068331540480*t + 10375112294400*t^2 + 447820800000*t^3)*x^8 +
    ((-18163626098688) + (-15936670310400)*t + (-2042062848000)*t^2)*x^9 +
    (7961389793280 + 3027057868800*t)*x^10 +
    (-1465733283840)*x^11) / 27179089920

def s (t x : ℝ) : ℝ :=
  ((67315710 + (-105141750)*t + (-162942150)*t^2 + (-3872127000)*t^3) +
    ((-515480784) + 1579403280*t + 117070976400*t^2 + 238028280000*t^3)*x^1 +
    (568127952 + (-499858506000)*t + (-2937713562000)*t^2 + (-2545981200000)*t^3)*x^2 +
    (505773051392 + 8778083095040*t + 22405503859200*t^2 + 10845448320000*t^3)*x^3 +
    ((-7311813241600) + (-55044588256000)*t + (-78817862592000)*t^2 + (-23099591760000)*t^3)*x^4 +
    (40214562232320 + 170242019942400*t + 147833688038400*t^2 + 26260682112000*t^3)*x^5 +
    ((-113130126534656) + (-290864326645760)*t + (-153222861388800)*t^2 + (-15277274880000)*t^3)*x^6 +
    (179703287185408 + 280546652323840*t + 83000898355200*t^2 + 3582566400000*t^3)*x^7 +
    ((-163472634888192) + (-143430032793600)*t + (-18378565632000)*t^2)*x^8 +
    (79613897932800 + 30270578688000*t)*x^9 +
    (-16123066122240)*x^10) / 27179089920

theorem deriv_S (t : ℝ) (x : ℝ) :
    HasDerivAt (S t) (s t x) x := by
  have h := ((((((((((((hasDerivAt_const x (((-632835) + (-13770225)*t + 51938775*t^2 + (-66370500)*t^3) : ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul ((67315710 + (-105141750)*t + (-162942150)*t^2 + (-3872127000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (((-257740392) + 789701640*t + 58535488200*t^2 + 119014140000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul ((189375984 + (-166619502000)*t + (-979237854000)*t^2 + (-848660400000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul ((126443262848 + 2194520773760*t + 5601375964800*t^2 + 2711362080000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (((-1462362648320) + (-11008917651200)*t + (-15763572518400)*t^2 + (-4619918352000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul ((6702427038720 + 28373669990400*t + 24638948006400*t^2 + 4376780352000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (((-16161446647808) + (-41552046663680)*t + (-21888980198400)*t^2 + (-2182467840000)*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul ((22462910898176 + 35068331540480*t + 10375112294400*t^2 + 447820800000*t^3) : ℝ))).add
    (((hasDerivAt_id' x).pow 9).const_mul (((-18163626098688) + (-15936670310400)*t + (-2042062848000)*t^2) : ℝ))).add
    (((hasDerivAt_id' x).pow 10).const_mul ((7961389793280 + 3027057868800*t) : ℝ))).add
    (((hasDerivAt_id' x).pow 11).const_mul ((-1465733283840) : ℝ))).div_const 27179089920
  convert! h using 1
  unfold s
  norm_num
  ring


def damping (t z : ℝ) : ℝ :=
  7*z^3 + 5*Seventh.a t*z^2 + 3*Seventh.b t*z + Seventh.c t

theorem deriv_damping (t z : ℝ) : HasDerivAt (damping t) (D t z) z := by
  have h := hasDerivAt_id' z
  have H := (((((h.pow 3).const_mul 7).add
    ((h.pow 2).const_mul (5*Seventh.a t))).add
      (h.const_mul (3*Seventh.b t))).add_const (Seventh.c t))
  convert! H using 1
  unfold D Seventh.a Seventh.b
  norm_num
  ring

def J (t z : ℝ) := damping t z + 2*z*D t z

def T (t z : ℝ) :=
  -(1-z) * (J t z*Q t z + z*(1-z) *
    ((3*z*D t z + 2*z^2*d t z)*P t z^2 +
      (damping t z^2 + 4*z*damping t z*D t z)*P t z + damping t z^3))

theorem first (t z : ℝ) :
    (2*z-1)*P t z - 2*z*(1-z)*p t z = -(1-z)*damping t z := by
  unfold P p damping Seventh.a Seventh.b Seventh.c
  ring

theorem second (t z : ℝ) :
    q t z = (1-z)*(J t z*P t z + damping t z^2)/2 := by
  unfold q J D P damping Seventh.a Seventh.b Seventh.c
  ring

theorem origin (t : ℝ) : Q t 1 = 0 := by
  unfold Q
  ring

theorem third (t z : ℝ) :
    T t z = Seventh.C t/2 + ((2*z-1)*S t z - 2*z*(1-z)*s t z) := by
  unfold T J D d P Q damping S s Seventh.C Seventh.a Seventh.b Seventh.c
  ring

end Rotor.Drift.Polar
end
