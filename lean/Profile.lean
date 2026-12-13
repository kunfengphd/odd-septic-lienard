module

public import Physical
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Sign information for the septic profile

With z = 2h, S and W are the cubic numerators of the derivatives of k.
The function W(z)/z² is increasing if b is positive and c is negative.
This observation and the mean value theorem avoid a separate appeal to
Descartes' rule of signs.
-/
open Set Filter
open scoped Topology
namespace Septic.Profile
open Septic.Physical
noncomputable section

def S (a b c z : ℝ) : ℝ := 35*z^3 + 15*a*z^2 + 3*b*z - c

def W (a b c z : ℝ) : ℝ := 35*z^3 + 5*a*z^2 - b*z + c

def k₁ (ε a b c h : ℝ) : ℝ := ε * S a b c (2*h) / Real.sqrt (2*h)^3

def k₂ (ε a b c h : ℝ) : ℝ := 3 * ε * W a b c (2*h) / Real.sqrt (2*h)^5

variable {a b c ε h z u v w d e m : ℝ}

theorem polynomial_derivative (a b c z : ℝ) :
    HasDerivAt (P a b c) (21*z^2 + 10*a*z + 3*b) z := by
  have h₁ := ((hasDerivAt_pow 3 z).const_mul (7 : ℝ)).add
    ((hasDerivAt_pow 2 z).const_mul (5*a))
  convert! (h₁.add ((hasDerivAt_id' z).const_mul (3*b))).add_const c using 1
  norm_num
  ring

theorem S_derivative (a b c z : ℝ) :
    HasDerivAt (S a b c) (105*z^2 + 30*a*z + 3*b) z := by
  have h₁ := ((hasDerivAt_pow 3 z).const_mul (35 : ℝ)).add
    ((hasDerivAt_pow 2 z).const_mul (15*a))
  convert! (h₁.add ((hasDerivAt_id' z).const_mul (3*b))).sub_const c using 1
  norm_num
  ring

theorem sqrt_derivative (hh : 0 < h) :
    HasDerivAt (fun x : ℝ => Real.sqrt (2*x)) (1 / Real.sqrt (2*h)) h := by
  convert! ((hasDerivAt_id' h).const_mul (2 : ℝ)).sqrt (mul_pos two_pos hh).ne' using 1
  ring

theorem k_derivative (hh : 0 < h) : HasDerivAt (k ε a b c) (k₁ ε a b c h) h := by
  have hp := ((polynomial_derivative a b c (2*h)).comp h
    ((hasDerivAt_id' h).const_mul (2:ℝ))).const_mul ε
  have hn := mul_pos two_pos hh
  have hs := Real.sqrt_pos.mpr hn
  convert! hp.fun_div (sqrt_derivative hh) hs.ne' using 1
  simp only [Function.comp_apply, k₁]
  field_simp
  rw [Real.sq_sqrt hn.le]
  unfold P S
  ring

theorem k₁_derivative (hh : 0 < h) : HasDerivAt (k₁ ε a b c) (k₂ ε a b c h) h := by
  have hp := ((S_derivative a b c (2*h)).comp h
    ((hasDerivAt_id' h).const_mul (2:ℝ))).const_mul ε
  have hn := mul_pos two_pos hh
  have hs := Real.sqrt_pos.mpr hn
  convert! hp.fun_div ((sqrt_derivative hh).pow 3) (pow_ne_zero 3 hs.ne') using 1
  simp only [Function.comp_apply, Pi.pow_apply, k₂, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rw [Real.sq_sqrt hn.le]
  unfold S W
  ring

theorem k_second (hh : 0 < h) : HasDerivAt (deriv (k ε a b c)) (k₂ ε a b c h) h := by
  apply (k₁_derivative hh).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hh] with t ht
  exact (k_derivative ht).deriv

theorem root_pair (huv : u < v) (hu : P a b c u = 0) (hv : P a b c v = 0) :
    7*(v^2+v*u+u^2) + 5*a*(v+u) + 3*b = 0 := by
  apply (mul_eq_zero.mp (show (v-u)*(7*(v^2+v*u+u^2) + 5*a*(v+u) + 3*b) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr huv.ne')
  unfold P at hu hv
  linear_combination hv - hu

theorem viete (huv : u < v) (hvw : v < w) (hu : P a b c u = 0)
    (hv : P a b c v = 0) (hw : P a b c w = 0) :
    5*a = -7*(u+v+w) ∧ 3*b = 7*(u*v+v*w+u*w) ∧ c = -7*u*v*w := by
  have h₁ := root_pair huv hu hv
  have h₂ := root_pair hvw hv hw
  have ha : 5*a = -7*(u+v+w) := by
    have hz : (w-u)*(5*a - -7*(u+v+w)) = 0 := by linear_combination h₂ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (huv.trans hvw).ne'))
  have hb : 3*b = 7*(u*v+v*w+u*w) := by linear_combination h₁ - (v+u)*ha
  refine ⟨ha,hb,?_⟩
  unfold P at hu
  linear_combination hu - u^2*ha - u*hb

theorem coeff_signs (hu₀ : 0 < u) (huv : u < v) (hvw : v < w)
    (hu : P a b c u = 0) (hv : P a b c v = 0) (hw : P a b c w = 0) :
    a < 0 ∧ 0 < b ∧ c < 0 := by
  obtain ⟨ha,hb,hc⟩ := viete huv hvw hu hv hw
  have hv₀ := hu₀.trans huv
  have hw₀ := hv₀.trans hvw
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [mul_pos hu₀ hv₀, mul_pos hv₀ hw₀, mul_pos hu₀ hw₀]
  · rw [hc]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) hu₀) hv₀) hw₀


theorem W_positive_right (hb : 0 < b) (hc : c < 0)
    (hu : 0 < u) (huv : u < v) (hw : 0 ≤ W a b c u) : 0 < W a b c v := by
  have hv := hu.trans huv
  have aux : 0 < 35*u^2*v^2 + b*u*v - c*(u+v) :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos hc (add_pos hu hv)).trans
      (add_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hu)) (sq_pos_of_pos hv))
        (mul_pos (mul_pos hb hu) hv)))
  have eq : u^2 * W a b c v =
      v^2 * W a b c u + (v-u)*(35*u^2*v^2 + b*u*v - c*(u+v)) := by
    unfold W
    ring
  have pos : 0 < u^2 * W a b c v := by
    rw [eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hw) (mul_pos (sub_pos.mpr huv) aux)
  exact pos_of_mul_pos_right pos (sq_nonneg _)

theorem k₂_positive_right (hε : 0 < ε) (hb : 0 < b) (hc : c < 0)
    (hu : 0 < u) (huv : u < v) (hw : 0 < k₂ ε a b c u) : 0 < k₂ ε a b c v := by
  have h₃ : 0 < 3*ε := mul_pos (by norm_num) hε
  have hs (x : ℝ) (hx : 0 < x) : 0 < Real.sqrt (2*x)^5 :=
    pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos hx)) 5
  unfold k₂ at hw ⊢
  have hnum := (lt_div_iff₀ (hs u hu)).mp hw
  rw [zero_mul] at hnum
  have h₀ := pos_of_mul_pos_right hnum h₃.le
  exact div_pos (mul_pos h₃ (W_positive_right hb hc (mul_pos two_pos hu)
    (mul_lt_mul_of_pos_left huv two_pos) h₀.le)) (hs v (hu.trans huv))

/-- An increase in k' at two positive arguments forces positive
curvature at the second argument and at every larger argument. -/
theorem upper_curvature (hε : 0 < ε) (hb : 0 < b) (hc : c < 0)
    (hu : 0 < u) (huv : u < v) (hinc : k₁ ε a b c u < k₁ ε a b c v) :
    ∀ z ≥ v, 0 < k₂ ε a b c z := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (k₁ ε a b c) (k₂ ε a b c) huv
    (fun _ hy => (k₁_derivative (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun _ hy => k₁_derivative (hu.trans hy.1))
  have hp : 0 < k₂ ε a b c x := by
    rw [he]
    exact div_pos (sub_pos.mpr hinc) (sub_pos.mpr huv)
  exact fun z hz => k₂_positive_right hε hb hc (hu.trans hx.1) (hx.2.trans_le hz) hp

theorem k₁_increasing (hv : 0 < v) (hp : ∀ z ≥ v, 0 < k₂ ε a b c z) :
    StrictMonoOn (k₁ ε a b c) (Ici v) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici v) ?_ ?_
  · exact fun x hx => (k₁_derivative (hv.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hvx : v ≤ x := interior_subset hx
    rw [(k₁_derivative (hv.trans_le hvx)).deriv]
    exact hp x hvx

/-- Signs at the two endpoints follow algebraically from the roots of P. -/
theorem k₁_at_roots (hε : 0 < ε) (hu₀ : 0 < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    k₁ ε a b c d < 0 ∧ 0 < k₁ ε a b c e := by
  have hd₀ := hu₀.trans hud
  have he₀ := hd₀.trans hde
  obtain ⟨ha,hb,hc⟩ := viete (by linarith : 2*u < 2*d) (by linarith : 2*d < 2*e) hu hd he
  have sd : S a b c (2*d) = 112*d*(d-u)*(d-e) := by
    unfold S
    linear_combination 3*(2*d)^2*ha + (2*d)*hb - hc
  have se : S a b c (2*e) = 112*e*(e-u)*(e-d) := by
    unfold S
    linear_combination 3*(2*e)^2*ha + (2*e)*hb - hc
  unfold k₁
  rw [sd, se]
  refine ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε ?_) ?_, div_pos (mul_pos hε ?_) ?_⟩
  · exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hd₀) (sub_pos.mpr hud))
      (sub_neg.mpr hde)
  · exact pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos hd₀)) _
  · exact mul_pos (mul_pos (mul_pos (by norm_num) he₀) (sub_pos.mpr (hud.trans hde)))
      (sub_pos.mpr hde)
  · exact pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos he₀)) _

structure Turn (ε a b c d e m : ℝ) : Prop where
  dm : d < m
  me : m < e
  zero : k₁ ε a b c m = 0
  neg : ∀ x ∈ Ico d m, k₁ ε a b c x < 0
  pos : ∀ x > m, 0 < k₁ ε a b c x
  curve : ∀ x ≥ m, 0 < k₂ ε a b c x

theorem exists_turn (hε : 0 < ε) (hu₀ : 0 < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    ∃ m, Turn ε a b c d e m := by
  have hd₀ := hu₀.trans hud
  obtain ⟨_,hb,hc⟩ := coeff_signs (mul_pos two_pos hu₀) (by linarith : 2*u < 2*d)
    (by linarith : 2*d < 2*e) hu hd he
  obtain ⟨hl,hr⟩ := k₁_at_roots hε hu₀ hud hde hu hd he
  have hcont : ContinuousOn (k₁ ε a b c) (Icc d e) :=
    fun _ hy => (k₁_derivative (hd₀.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hz⟩ := intermediate_value_Icc hde.le hcont
    (show (0:ℝ) ∈ Icc (k₁ ε a b c d) (k₁ ε a b c e) from ⟨hl.le,hr.le⟩)
  have hdm := hm.1.lt_of_ne fun h => hl.ne (h.symm ▸ hz)
  have hme := hm.2.lt_of_ne fun h => hr.ne' (h ▸ hz)
  have hcv := upper_curvature hε hb hc hd₀ hdm (hl.trans_eq hz.symm)
  refine ⟨m,hdm,hme,hz,?_,?_,hcv⟩
  · intro x hx
    by_contra! hnonneg
    have hdx := hx.1.lt_of_ne fun h => (show k₁ ε a b c d < k₁ ε a b c x from
        hl.trans_le hnonneg).ne (congrArg _ h)
    have hcv' := upper_curvature hε hb hc hd₀ hdx (hl.trans_le hnonneg)
    have hlt := k₁_increasing (hd₀.trans hdx) hcv'
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.2.le) hx.2
    exact hlt.not_ge (hz.le.trans hnonneg)
  · intro x hx
    exact hz.symm.trans_lt (k₁_increasing (hd₀.trans hdm) hcv
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx)

theorem Turn.unique (ht : Turn ε a b c d e m) (hx : d ≤ h) :
    k₁ ε a b c h = 0 ↔ h = m := by
  rcases lt_trichotomy h m with l | rfl | g
  · exact iff_of_false (ht.neg _ ⟨hx,l⟩).ne l.ne
  · exact iff_of_true ht.zero rfl
  · exact iff_of_false (ht.pos _ g).ne' g.ne'


/-- The sign conclusion of (13), stated in terms of the actual derivatives
of the physical profile on the height half-line. -/
theorem profile_signs (hε : 0 < ε) (hu₀ : 0 < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    ∃ m ∈ Ioo d e,
      (∀ x ≥ d, deriv (k ε a b c) x = 0 ↔ x = m) ∧
      (∀ x ∈ Ico d m, deriv (k ε a b c) x < 0) ∧
      (∀ x > m, 0 < deriv (k ε a b c) x) ∧
      (∀ x ≥ m, 0 < deriv (deriv (k ε a b c)) x) := by
  obtain ⟨m,ht⟩ := exists_turn hε hu₀ hud hde hu hd he
  have hd₀ := hu₀.trans hud
  have hm₀ := hd₀.trans ht.dm
  refine ⟨m,⟨ht.dm,ht.me⟩,?_,?_,?_,?_⟩
  · intro x hx
    rw [(k_derivative (hd₀.trans_le hx)).deriv]
    exact ht.unique hx
  · intro x hx
    rw [(k_derivative (hd₀.trans_le hx.1)).deriv]
    exact ht.neg x hx
  · intro x hx
    rw [(k_derivative (hm₀.trans hx)).deriv]
    exact ht.pos x hx
  · intro x hx
    rw [(k_second (hm₀.trans_le hx)).deriv]
    exact ht.curve x hx

/-- Two distinct real roots determine the third. No simplicity of the
remaining factor is needed here. -/
theorem roots_factor (huv : u < v) (hu : P a b c u = 0) (hv : P a b c v = 0) :
    ∃ w, (∀ z, P a b c z = 7*(z-u)*(z-v)*(z-w)) ∧
      (∀ z, S a b c z =
        7*((z+v)*(z-u)*(z-w) + 2*z*(z-v)*(z-w) + 2*z*(z-u)*(z-v))) := by
  let w := -5*a/7-u-v
  have ha : 5*a = -7*(u+v+w) := by unfold w; ring
  have h := root_pair huv hu hv
  have hb : 3*b = 7*(u*v+v*w+u*w) := by linear_combination h - (v+u)*ha
  have hc : c = -7*u*v*w := by
    unfold P at hu
    linear_combination hu - u^2*ha - u*hb
  refine ⟨w,?_,?_⟩
  · intro z
    unfold P
    linear_combination z^2*ha + z*hb + hc
  · intro z
    unfold S
    linear_combination 3*z^2*ha + z*hb - hc

/-- A last positive root preceded by a distinct one implies a strictly
positive derivative thereafter, including the case of a nonpositive third root. -/
theorem after_last_root (hε : 0 < ε) (hd₀ : 0 < d) (hud : u < d)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0)
    (hlast : ∀ z > 2*d, P a b c z ≠ 0) (hh : d < h) :
    0 < deriv (k ε a b c) h := by
  obtain ⟨w,hp,hs⟩ := roots_factor (by linarith : 2*u < 2*d) hu hd
  have hw : w ≤ 2*d := by
    by_contra! hlt
    exact hlast w hlt (by rw [hp, sub_self, mul_zero])
  have hh₀ := hd₀.trans hh
  have hz := mul_pos two_pos hh₀
  rw [(k_derivative hh₀).deriv]
  unfold k₁
  rw [hs]
  refine div_pos (mul_pos hε (mul_pos (by norm_num) ?_))
    (pow_pos (Real.sqrt_pos.mpr hz) _)
  have h₁ : 0 < 2*h-2*u := by linarith
  have h₂ : 0 < 2*h-2*d := by linarith
  have h₃ : 0 < 2*h-w := by linarith
  have h₄ := mul_pos two_pos hz
  exact add_pos (add_pos
    (mul_pos (mul_pos (add_pos hz (mul_pos two_pos hd₀)) h₁) h₃)
    (mul_pos (mul_pos h₄ h₂) h₃)) (mul_pos (mul_pos h₄ h₁) h₂)


theorem factorization (huv : u < v) (hvw : v < w) (hu : P a b c u = 0)
    (hv : P a b c v = 0) (hw : P a b c w = 0) (z : ℝ) :
    P a b c z = 7*(z-u)*(z-v)*(z-w) := by
  obtain ⟨ha,hb,hc⟩ := viete huv hvw hu hv hw
  unfold P
  linear_combination z^2*ha + z*hb + hc

theorem k_zero (hp : P a b c (2*u) = 0) : k ε a b c u = 0 := by
  simp [k,hp]

theorem k_signs (hε : 0 < ε) (hu₀ : 0 < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    (∀ x ∈ Ioo 0 u, k ε a b c x < 0) ∧ (∀ x ∈ Ioo u d, 0 < k ε a b c x) ∧
    (∀ x ∈ Ioo d e, k ε a b c x < 0) ∧ (∀ x > e, 0 < k ε a b c x) := by
  have fact (x : ℝ) : k ε a b c x =
      ε * (7*(2*x-2*u)*(2*x-2*d)*(2*x-2*e)) / Real.sqrt (2*x) := by
    rw [k,factorization (by linarith : 2*u < 2*d) (by linarith : 2*d < 2*e) hu hd he]
  have den (x : ℝ) (hx : 0 < x) := Real.sqrt_pos.mpr (mul_pos two_pos hx)
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ⟨hx,hxu⟩
    rw [fact]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) (by linarith)) (by linarith))) (den x hx)
  · rintro x ⟨hux,hxd⟩
    rw [fact]
    exact div_pos (mul_pos hε (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith))) (den x (hu₀.trans hux))
  · rintro x ⟨hdx,hxe⟩
    rw [fact]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)))
        (den x (hu₀.trans (hud.trans hdx)))
  · intro x hex
    rw [fact]
    exact div_pos (mul_pos hε (mul_pos
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)))
        (den x (hu₀.trans (hud.trans (hde.trans hex))))

theorem k₂_cont (hh : 0 < h) : ContinuousAt (k₂ ε a b c) h := by
  have hn : Real.sqrt (2*h)^5 ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr (mul_pos two_pos hh)).ne'
  unfold k₂ W
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hn

/-- The hypotheses about the scalar profile in the comparison argument.
These omit all quantities that depend on the inverse branches. -/
structure ScalarData (d m t s : ℝ) (q dq w dw : ℝ → ℝ) : Prop where
  dm : d < m
  ms : m < s
  st : s ≤ t
  qC : ContinuousOn q (Icc d s)
  dqC : ContinuousOn dq (Icc d m)
  dwC : ContinuousOn dw (Icc d s)
  wC : ContinuousOn w (Icc m s)
  dqm : dq m = 0
  wm : w m = 0
  qD : ∀ x ∈ Ioo d m, HasDerivAt q (dq x) x
  qD2 : ∀ x ∈ Ioo d m, HasDerivAt dq (-dw x) x
  wD : ∀ x ∈ Ioo m s, HasDerivAt w (dw x) x
  qRight : ∀ x ∈ Ioo m s, HasDerivAt q (-w x) x
  q0 : ∀ x ∈ Icc d m, 0 ≤ q x
  dq0 : ∀ x ∈ Icc d m, 0 ≤ dq x
  dqPos : ∀ x ∈ Ioo d m, 0 < dq x
  dwpos : ∀ x ∈ Ioo m s, 0 < dw x
  cut : s = t ∨ q s = 0
  delta : 0 ≤ q s
  qmin : ∀ x ∈ Ioo m s, q s ≤ q x
  tail : ∀ x ∈ Ioo s t, 0 < dw x
  wC_full : ContinuousOn w (Icc d t)
  dwC_full : ContinuousOn dw (Icc d t)
  dwpos_full : ∀ x ∈ Ioo m t, 0 < dw x
  wD_full : ∀ x ∈ Ioo d t, HasDerivAt w (dw x) x

/-- The minimum of k gives the complete scalar data for every later
peak. The proof uses only physical derivatives and the two endpoint values. -/
theorem Turn.scalar_data {t : ℝ} (ht : Turn ε a b c d e m)
    (hd : 0 < d) (hkd : k ε a b c d = 0) (hke : k ε a b c e = 0) (hmt : m < t) :
    ScalarData d m t (min t e) (-(k ε a b c)) (-(k₁ ε a b c)) (k₁ ε a b c) (k₂ ε a b c) := by
  have hm := hd.trans ht.dm
  have hms := lt_min hmt ht.me
  have dec : StrictAntiOn (k ε a b c) (Icc d m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc d m)
    · exact fun x hx => (k_derivative (hd.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(k_derivative (hd.trans hx.1)).deriv]
      exact ht.neg x ⟨hx.1.le,hx.2⟩
  have inc : StrictMonoOn (k ε a b c) (Ici m) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici m)
    · exact fun x hx => (k_derivative (hm.trans_le hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(k_derivative (hm.trans hx)).deriv]
      exact ht.pos x hx
  refine ⟨ht.dm,hms,min_le_left t e,?_,?_,?_,?_,?_,ht.zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_⟩
  · exact fun _ hx => (k_derivative (hd.trans_le hx.1)).continuousAt.neg.continuousWithinAt
  · exact fun _ hx => (k₁_derivative (hd.trans_le hx.1)).continuousAt.neg.continuousWithinAt
  · exact fun _ hx => (k₂_cont (hd.trans_le hx.1)).continuousWithinAt
  · exact fun _ hx => (k₁_derivative (hm.trans_le hx.1)).continuousAt.continuousWithinAt
  · simp only [Pi.neg_apply, ht.zero, neg_zero]
  · exact fun _ hx => (k_derivative (hd.trans hx.1)).neg
  · exact fun _ hx => (k₁_derivative (hd.trans hx.1)).neg
  · exact fun _ hx => k₁_derivative (hm.trans hx.1)
  · exact fun _ hx => (k_derivative (hm.trans hx.1)).neg
  · intro x hx
    exact neg_nonneg.mpr ((dec.antitoneOn (left_mem_Icc.mpr ht.dm.le) hx hx.1).trans_eq hkd)
  · intro x hx
    rcases hx.2.eq_or_lt with h | h
    · simp [h, ht.zero]
    · exact neg_nonneg.mpr (ht.neg x ⟨hx.1,h⟩).le
  · exact fun x hx => neg_pos.mpr (ht.neg x ⟨hx.1.le,hx.2⟩)
  · exact fun x hx => ht.curve x hx.1.le
  · rcases le_total t e with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (by simp [min_eq_right h,hke])
  · exact neg_nonneg.mpr ((inc.monotoneOn (mem_Ici.mpr hms.le)
      (mem_Ici.mpr ht.me.le) (min_le_right t e)).trans_eq hke)
  · exact fun x hx => neg_le_neg (inc.monotoneOn (mem_Ici.mpr hx.1.le)
      (mem_Ici.mpr hms.le) hx.2.le)
  · exact fun x hx => ht.curve x (hms.trans hx.1).le
  · exact fun _ hx => (k₁_derivative (hd.trans_le hx.1)).continuousAt.continuousWithinAt
  · exact fun _ hx => (k₂_cont (hd.trans_le hx.1)).continuousWithinAt
  · exact fun x hx => ht.curve x hx.1.le
  · exact fun _ hx => k₁_derivative (hd.trans hx.1)

theorem full_scalar_data (hε : 0 < ε) (hu₀ : 0 < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    ∃ m, Turn ε a b c d e m ∧ ∀ t > m,
      ScalarData d m t (min t e) (-(k ε a b c)) (-(k₁ ε a b c)) (k₁ ε a b c) (k₂ ε a b c) := by
  obtain ⟨m,hm⟩ := exists_turn hε hu₀ hud hde hu hd he
  exact ⟨m,hm,fun _ h => hm.scalar_data (hu₀.trans hud) (k_zero hd) (k_zero he) h⟩


theorem no_three_positive_roots (hc : 0 ≤ c) (hu₀ : 0 < u) (huv : u < v) (hvw : v < w)
    (hu : P a b c u = 0) (hv : P a b c v = 0) (hw : P a b c w = 0) : False :=
  (coeff_signs hu₀ huv hvw hu hv hw).2.2.not_ge hc

end
end Septic.Profile
end
