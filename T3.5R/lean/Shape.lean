module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Derivative signs for the odd-degree family in Appendix D

All derivatives below are only required on the positive real axis.
The proof of D4 uses the signs at the two outer crossings as input.
It does not assume that the numerator of the first derivative has a simple zero.
-/
open Set

namespace T35.Shape
noncomputable section

structure Jet (P p q r : ℝ → ℝ) : Prop where
  dP : ∀ x > 0, HasDerivAt P (p x) x
  dp : ∀ x > 0, HasDerivAt p (q x) x
  dq : ∀ x > 0, HasDerivAt q (r x) x
  nonneg : ∀ x > 0, 0 ≤ r x

def G₁ (P p : ℝ → ℝ) (z : ℝ) : ℝ := 2 * z * p z - P z
def G₂ (P p q : ℝ → ℝ) (z : ℝ) : ℝ := 4 * z^2 * q z - 4 * z * p z + 3 * P z
def slope₁ (p q : ℝ → ℝ) (z : ℝ) : ℝ := p z + 2 * z * q z
def slope₂ (p q r : ℝ → ℝ) (z : ℝ) : ℝ := 4 * z^2 * r z + 4 * z * q z - p z

variable {P p q r : ℝ → ℝ} {a b z : ℝ}

lemma increment {f g : ℝ → ℝ} (hg : ∀ x > 0, HasDerivAt f (g x) x)
    (ha : 0 < a) (hab : a < b) :
    ∃ u ∈ Ioo a b, f b - f a = (b - a) * g u := by
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hg x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hg x (ha.trans hx.1))
  exact ⟨u, hu, (mul_comm _ _).trans ((eq_div_iff (sub_pos.mpr hab).ne').mp he) |>.symm⟩

namespace Jet
variable (J : Jet P p q r)
include J

lemma dG₁ (x : ℝ) (hx : 0 < x) : HasDerivAt (G₁ P p) (slope₁ p q x) x := by
  convert! ((((hasDerivAt_id' x).const_mul (2 : ℝ)).mul (J.dp x hx)).sub (J.dP x hx)) using 1
  unfold slope₁
  ring

lemma dslope₁ (x : ℝ) (hx : 0 < x) :
    HasDerivAt (slope₁ p q) (3 * q x + 2 * x * r x) x := by
  convert! (J.dp x hx).add (((hasDerivAt_id' x).const_mul (2 : ℝ)).mul (J.dq x hx)) using 1
  ring

lemma dG₂ (x : ℝ) (hx : 0 < x) : HasDerivAt (G₂ P p q) (slope₂ p q r x) x := by
  have T := ((hasDerivAt_pow 2 x).const_mul (4 : ℝ)).mul (J.dq x hx)
  have S := ((hasDerivAt_id' x).const_mul (4 : ℝ)).mul (J.dp x hx)
  convert! (T.sub S).add ((J.dP x hx).const_mul (3 : ℝ)) using 1
  unfold slope₂
  norm_num
  ring

lemma q_mono (ha : 0 < a) (hab : a < b) : q a ≤ q b := by
  obtain ⟨u, hu, he⟩ := increment J.dq ha hab
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_pos.mpr hab).le (J.nonneg u (ha.trans hu.1)))

lemma p_bound (ha : 0 < a) (hab : a < b) : p b - p a ≤ (b - a) * q b := by
  obtain ⟨u, hu, he⟩ := increment J.dp ha hab
  rw [he]
  exact mul_le_mul_of_nonneg_left (J.q_mono (ha.trans hu.1) hu.2) (sub_pos.mpr hab).le

/-- The D1 tail after a zero with nonnegative slope, given an earlier negative slope. -/
theorem tail (ha : 0 < a) (hab : a < b) (hpa : p a < 0)
    (hpb : 0 ≤ p b) (hPb : P b = 0) (hbz : b < z) : 0 < G₁ P p z := by
  have hb := ha.trans hab
  have hqb : 0 < q b := by
    by_contra! h
    linarith [J.p_bound ha hab, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hab).le h]
  have inc : ∀ {x y : ℝ}, b ≤ x → x < y → p x < p y := by
    intro x y hx hxy
    obtain ⟨u, hu, he⟩ := increment J.dp (hb.trans_le hx) hxy
    exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hxy)
      (hqb.trans_le (J.q_mono hb (hx.trans_lt hu.1))))
  have hpz := hpb.trans_lt (inc le_rfl hbz)
  obtain ⟨u, hu, he⟩ := increment J.dP hb hbz
  unfold G₁
  have hlt := mul_lt_mul_of_pos_left (inc hu.1.le hu.2) (sub_pos.mpr hbz)
  linarith [mul_pos (show 0 < z + b by linarith) hpz]

/-- Wherever G₁ has recovered to zero or above, both q and G₁' are positive. -/
lemma recovery (ha : 0 < a) (hpa : p a < 0) (hG : G₁ P p a < 0)
    (haz : a < z) (hz : 0 ≤ G₁ P p z) : 0 < q z ∧ 0 < slope₁ p q z := by
  obtain ⟨u, hu, he⟩ := increment J.dG₁ ha haz
  have hu₀ := ha.trans hu.1
  have hu₁ : 0 < slope₁ p q u := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr haz).le h]
  have hu₂ : 0 < q u := by
    by_contra! h
    unfold slope₁ at hu₁
    linarith [J.p_bound ha hu.1, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hu.1).le h,
      mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hu₀).le h]
  obtain ⟨v, hv, hv'⟩ := increment (g := fun x => 3 * q x + 2 * x * r x) J.dslope₁ hu₀ hu.2
  have hv₀ := hu₀.trans hv.1
  have hv₂ := hu₂.trans_le (J.q_mono hu₀ hv.1)
  have H := add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 3) hv₂)
    (mul_nonneg (mul_pos two_pos hv₀).le (J.nonneg v hv₀))
  exact ⟨hu₂.trans_le (J.q_mono hu₀ hu.2), by linarith [mul_pos (sub_pos.mpr hu.2) H]⟩


/-- Once G₁ is nonnegative at b, it remains strictly positive to its right. -/
lemma positive_after (ha : 0 < a) (hpa : p a < 0) (hG : G₁ P p a < 0)
    (hab : a < b) (hb : 0 ≤ G₁ P p b) (hbz : b < z) : 0 < G₁ P p z := by
  obtain ⟨hq, hs⟩ := J.recovery ha hpa hG hab hb
  have hb₀ := ha.trans hab
  obtain ⟨u, hu, he⟩ := increment J.dG₁ hb₀ hbz
  obtain ⟨v, hv, hv'⟩ := increment (g := fun x => 3 * q x + 2 * x * r x) J.dslope₁ hb₀ hu.1
  have hv₀ := hb₀.trans hv.1
  have hv₂ := hq.trans_le (J.q_mono hb₀ hv.1)
  have H := add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ) < 3) hv₂)
    (mul_nonneg (mul_pos two_pos hv₀).le (J.nonneg v hv₀))
  have hu' : 0 < slope₁ p q u := by linarith [mul_pos (sub_pos.mpr hu.1) H]
  linarith [mul_pos (sub_pos.mpr hbz) hu']

lemma slope₂_pos (ha : 0 < a) (hpa : p a < 0) (haz : a < z)
    (hq : 0 < q z) : 0 < slope₂ p q r z := by
  have hz := ha.trans haz
  have hr := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg z)) (J.nonneg z hz)
  unfold slope₂
  linarith [J.p_bound ha haz, mul_pos ha hq, mul_pos hz hq]

/-- D4. The first numerator vanishes exactly once after a. The second numerator is
strictly positive starting at that point, including the point itself. -/
theorem single_turn (ha : 0 < a) (hab : a < b)
    (hPa : P a = 0) (hPb : P b = 0) (hpa : p a < 0) (hpb : 0 < p b) :
    ∃ m ∈ Ioo a b, G₁ P p m = 0 ∧
      (∀ x ∈ Ico a m, G₁ P p x < 0) ∧
      (∀ x > m, 0 < G₁ P p x) ∧
      (∀ x ≥ m, 0 < G₂ P p q x) := by
  have hGa : G₁ P p a < 0 := by
    rw [G₁, hPa, sub_zero]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos ha) hpa
  have hGb : 0 < G₁ P p b := by
    rw [G₁, hPb, sub_zero]
    exact mul_pos (mul_pos two_pos (ha.trans hab)) hpb
  obtain ⟨m, hm, hem⟩ := intermediate_value_Icc hab.le
    (show ContinuousOn (G₁ P p) (Icc a b) from
      fun x hx => (J.dG₁ x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (G₁ P p a) (G₁ P p b) from ⟨hGa.le, hGb.le⟩)
  have ham := hm.1.lt_of_ne (fun h => hGa.ne (h.symm ▸ hem))
  have hmb := hm.2.lt_of_ne (fun h => hGb.ne' (h ▸ hem))
  refine ⟨m, ⟨ham, hmb⟩, hem, ?_, fun x hx => J.positive_after ha hpa hGa ham hem.ge hx, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rwa [← h]
    by_contra! hn
    exact (J.positive_after ha hpa hGa h hn hx.2).ne' hem
  · intro x hx
    obtain ⟨hq, hs⟩ := J.recovery ha hpa hGa ham hem.ge
    have hm₀ := ha.trans ham
    have hG₂ : 0 < G₂ P p q m := by
      have hid : G₂ P p q m = 2 * m * slope₁ p q m - 3 * G₁ P p m := by
        unfold G₁ G₂ slope₁
        ring
      rw [hid, hem, mul_zero, sub_zero]
      exact mul_pos (mul_pos two_pos hm₀) hs
    rcases hx.eq_or_lt with h | h
    · rwa [← h]
    obtain ⟨u, hu, he⟩ := increment J.dG₂ hm₀ h
    have hsu := J.slope₂_pos ha hpa (ham.trans hu.1) (hq.trans_le (J.q_mono hm₀ hu.1))
    linarith [mul_pos (sub_pos.mpr h) hsu]


/-- A negative value in the second gap and three distinct roots suffice to
obtain the derivative signs used at the outer two crossings. -/
lemma outer_slopes {c w : ℝ} (ha : 0 < a) (hab : a < b) (hbw : b < w) (hwc : w < c)
    (hPa : P a = 0) (hPb : P b = 0) (hPc : P c = 0) (hPw : P w < 0) :
    p b < 0 ∧ 0 < p c := by
  have hb := ha.trans hab
  have hw := hb.trans hbw
  obtain ⟨s, hs, hs'⟩ := increment J.dP ha hab
  obtain ⟨u, hu, hu'⟩ := increment J.dP hb hbw
  obtain ⟨v, hv, hv'⟩ := increment J.dP hw hwc
  have ps : p s = 0 := (mul_eq_zero.mp (show (b - a) * p s = 0 by
    rw [← hs', hPa, hPb, sub_zero])).resolve_left (sub_pos.mpr hab).ne'
  have pu : p u < 0 := by
    by_contra! h
    linarith [mul_nonneg (sub_pos.mpr hbw).le h]
  have pv : 0 < p v := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hwc).le h]
  constructor
  · by_contra! h
    have qb : 0 ≤ q b := by
      by_contra! hq
      linarith [J.p_bound (ha.trans hs.1) hs.2, mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) hq]
    obtain ⟨t, ht, ht'⟩ := increment J.dp hb hu.1
    linarith [mul_nonneg (sub_pos.mpr hu.1).le (qb.trans (J.q_mono hb ht.1))]
  · have huv := hu.2.trans hv.1
    have qv : 0 < q v := by
      by_contra! hq
      linarith [J.p_bound (hb.trans hu.1) huv,
        mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr huv).le hq]
    obtain ⟨t, ht, ht'⟩ := increment J.dp (hw.trans hv.1) hv.2
    linarith [mul_pos (sub_pos.mpr hv.2) (qv.trans_le (J.q_mono (hw.trans hv.1) ht.1))]

end Jet

def k (ε : ℝ) (P : ℝ → ℝ) (h : ℝ) := ε * P (2*h) / Real.sqrt (2*h)
def k₁ (ε : ℝ) (P p : ℝ → ℝ) (h : ℝ) := ε * G₁ P p (2*h) / Real.sqrt (2*h)^3
def k₂ (ε : ℝ) (P p q : ℝ → ℝ) (h : ℝ) := ε * G₂ P p q (2*h) / Real.sqrt (2*h)^5

lemma sqrt_twice {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun x : ℝ => Real.sqrt (2*x)) (1 / Real.sqrt (2*h)) h := by
  convert! ((hasDerivAt_id' h).const_mul (2 : ℝ)).sqrt (mul_pos two_pos hh).ne' using 1
  ring

namespace Jet
variable (J : Jet P p q r) {ε h : ℝ}
include J

lemma dk (hh : 0 < h) : HasDerivAt (k ε P) (k₁ ε P p h) h := by
  have hn := mul_pos two_pos hh
  have hp := ((J.dP (2*h) hn).comp h ((hasDerivAt_id' h).const_mul (2:ℝ))).const_mul ε
  have hs := Real.sqrt_pos.mpr hn
  convert! hp.fun_div (sqrt_twice hh) hs.ne' using 1
  simp only [Function.comp_apply, k₁]
  field_simp
  rw [Real.sq_sqrt hn.le]
  unfold G₁
  ring

lemma dk₁ (hh : 0 < h) : HasDerivAt (k₁ ε P p) (k₂ ε P p q h) h := by
  have hn := mul_pos two_pos hh
  have hp := ((J.dG₁ (2*h) hn).comp h ((hasDerivAt_id' h).const_mul (2:ℝ))).const_mul ε
  have hs := Real.sqrt_pos.mpr hn
  convert! hp.fun_div ((sqrt_twice hh).pow 3) (pow_ne_zero 3 hs.ne') using 1
  simp only [Function.comp_apply, Pi.pow_apply, k₂, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rw [Real.sq_sqrt hn.le]
  unfold G₁ G₂ slope₁
  ring

lemma ddk (hh : 0 < h) : HasDerivAt (deriv (k ε P)) (k₂ ε P p q h) h := by
  apply (J.dk₁ hh).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hh] with t ht
  exact (J.dk ht).deriv

/-- D4 in the height variable. The input roots a,b,c refer to the z variable.
The conclusion controls both derivatives on the full unbounded tail. -/
theorem shape {c w : ℝ} (hε : 0 < ε) (ha : 0 < a) (hab : a < b)
    (hbw : b < w) (hwc : w < c) (hPa : P a = 0) (hPb : P b = 0)
    (hPc : P c = 0) (hPw : P w < 0) :
    ∃ m ∈ Ioo (b/2) (c/2), deriv (k ε P) m = 0 ∧
      (∀ x ∈ Ico (b/2) m, deriv (k ε P) x < 0) ∧
      (∀ x > m, 0 < deriv (k ε P) x) ∧
      (∀ x ≥ m, 0 < deriv (deriv (k ε P)) x) := by
  obtain ⟨pb, pc⟩ := J.outer_slopes ha hab hbw hwc hPa hPb hPc hPw
  obtain ⟨s, ⟨hs, hs'⟩, he, hl, hr, hq⟩ :=
    J.single_turn (ha.trans hab) (hbw.trans hwc) hPb hPc pb pc
  refine ⟨s/2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [(J.dk (by linarith : 0 < s/2)).deriv, k₁, mul_div_cancel₀ _ two_ne_zero, he,
      mul_zero, zero_div]
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hx
    have hx₀ : 0 < x := by linarith
    rw [(J.dk hx₀).deriv, k₁]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (hl _ ⟨by linarith, by linarith⟩))
      (pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos hx₀)) _)
  · intro x hx
    have hx₀ : 0 < x := by linarith
    rw [(J.dk hx₀).deriv, k₁]
    exact div_pos (mul_pos hε (hr _ (by linarith)))
      (pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos hx₀)) _)
  · intro x hx
    have hx₀ : 0 < x := by linarith
    rw [(J.ddk hx₀).deriv, k₂]
    exact div_pos (mul_pos hε (hq _ (by linarith)))
      (pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos hx₀)) _)

end Jet


/-- D4, the terminal square completion. Analytic estimates on the two integrals
are hypotheses. In particular, the sign still holds at a stationary point. -/
theorem weighted_schwarzian {H T I K D Z v δ p : ℝ}
    (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hH : 0 < H)
    (hD : D < K - I)
    (hZ : 3 * H + T - p * v * I + I^2 / 2 < Z)
    (hT : v * δ * K + v^2 * (p - δ)^2 / 2 < T) :
    0 < Z - v * δ * D := by
  linarith [sq_nonneg (I - v * (p - δ)),
    mul_le_mul_of_nonneg_left hD.le (mul_nonneg hv hδ)]

end
end T35.Shape

#print axioms T35.Shape.Jet.tail
#print axioms T35.Shape.Jet.single_turn
#print axioms T35.Shape.weighted_schwarzian

#print axioms T35.Shape.Jet.shape
