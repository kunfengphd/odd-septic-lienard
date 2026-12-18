module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Logarithmic ratios and Schwarzian transport

In the peak variable, `P` and `Q` are the velocities of the endpoints
`X₊` and `X₋`. Thus `schwarz P` is the Schwarzian of `X₊`.
In the height variable, the three variational equations are explicit
hypotheses. The local statements do not assert existence of an ODE solution.
-/

open Filter
open scoped Topology

namespace Septic.Flow

noncomputable section

def slope (P : ℝ → ℝ) (t : ℝ) : ℝ := deriv P t / P t

def schwarz (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (slope P) t - (slope P t)^2 / 2

def ratioLog (P Q : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (P t / Q t)

def prodLog (P Q : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (P t * Q t)

def Z (P Q : ℝ → ℝ) (t : ℝ) : ℝ := schwarz P t - schwarz Q t

structure Regular (P : ℝ → ℝ) (t : ℝ) : Prop where
  pos : 0 < P t
  near : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ P s
  second : DifferentiableAt ℝ (deriv P) t

variable {P Q : ℝ → ℝ} {t : ℝ}

theorem Regular.first (hP : Regular P t) : DifferentiableAt ℝ P t :=
  hP.near.self_of_nhds

theorem Regular.slope_diff (hP : Regular P t) : DifferentiableAt ℝ (slope P) t :=
  hP.second.div hP.first hP.pos.ne'

theorem ratioLog_derivative (hp : DifferentiableAt ℝ P t)
    (hq : DifferentiableAt ℝ Q t) (hp0 : P t ≠ 0) (hq0 : Q t ≠ 0) :
    HasDerivAt (ratioLog P Q) (slope P t - slope Q t) t := by
  have H := (hp.hasDerivAt.fun_div hq.hasDerivAt hq0).log (div_ne_zero hp0 hq0)
  convert! H using 1
  unfold slope
  field_simp

theorem prodLog_derivative (hP : Regular P t) (hQ : Regular Q t) :
    HasDerivAt (prodLog P Q) (slope P t + slope Q t) t := by
  have hp0 := hP.pos.ne'
  have hq0 := hQ.pos.ne'
  have H := (hP.first.hasDerivAt.fun_mul hQ.first.hasDerivAt).log (mul_ne_zero hp0 hq0)
  convert! H using 1
  unfold slope
  field_simp

theorem ratioLog_second (hP : Regular P t) (hQ : Regular Q t) :
    HasDerivAt (deriv (ratioLog P Q)) (deriv (slope P) t - deriv (slope Q) t) t := by
  apply (hP.slope_diff.hasDerivAt.fun_sub hQ.slope_diff.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [hP.near, hQ.near, hP.first.continuousAt.eventually_ne hP.pos.ne',
    hQ.first.continuousAt.eventually_ne hQ.pos.ne'] with s hp hq hp0 hq0
  exact (ratioLog_derivative hp hq hp0 hq0).deriv

/-- Equation (14), including both actual derivatives of the logarithmic ratio. -/
theorem schwarz_difference (hP : Regular P t) (hQ : Regular Q t) :
    Z P Q t = deriv (deriv (ratioLog P Q)) t -
      deriv (ratioLog P Q) t * deriv (prodLog P Q) t / 2 := by
  rw [(ratioLog_second hP hQ).deriv,
    (ratioLog_derivative hP.first hQ.first hP.pos.ne' hQ.pos.ne').deriv,
    (prodLog_derivative hP hQ).deriv]
  unfold Z schwarz
  ring

/-- F is a primitive of the coefficient vδ occurring in the weight. -/
def weight (P Q F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-F t - prodLog P Q t / 2)

theorem weight_formula (hP : Regular P t) (hQ : Regular Q t) (F : ℝ → ℝ) :
    weight P Q F t = Real.exp (-F t) / Real.sqrt (P t * Q t) := by
  have hm := mul_pos hP.pos hQ.pos
  unfold weight prodLog
  rw [Real.exp_sub, ← Real.log_sqrt hm.le, Real.exp_log (Real.sqrt_pos.2 hm)]

theorem weighted_derivative {F : ℝ → ℝ} {w : ℝ}
    (hP : Regular P t) (hQ : Regular Q t) (hF : HasDerivAt F w t) :
    HasDerivAt (fun x => weight P Q F x * deriv (ratioLog P Q) x)
      (weight P Q F t * (Z P Q t - w * deriv (ratioLog P Q) t)) t := by
  have hC := (prodLog_derivative hP hQ).differentiableAt.hasDerivAt
  have hD := (ratioLog_second hP hQ).differentiableAt.hasDerivAt
  have hW : HasDerivAt (weight P Q F)
      (weight P Q F t * (-w - deriv (prodLog P Q) t / 2)) t :=
    (hF.neg.fun_sub (hC.div_const 2)).exp
  rw [schwarz_difference hP hQ]
  convert! hW.mul hD using 1
  ring

theorem weighted_positive {F : ℝ → ℝ} {w : ℝ}
    (hP : Regular P t) (hQ : Regular Q t) (hF : HasDerivAt F w t)
    (hz : 0 < Z P Q t - w * deriv (ratioLog P Q) t) :
    0 < deriv (fun x => weight P Q F x * deriv (ratioLog P Q) x) t := by
  rw [(weighted_derivative hP hQ hF).deriv]
  exact mul_pos (Real.exp_pos _) hz

/-- At a given height, `a, b, c` are the first three derivatives of the
velocity field in its state variable. `P, R, T` represent X_t, X_tt and
X_ttt along this flow. -/
structure Variation (P R T : ℝ → ℝ) (h a b c : ℝ) : Prop where
  first : HasDerivAt P (a * P h) h
  second : HasDerivAt R (a * R h + b * P h ^ 2) h
  third : HasDerivAt T (a * T h + 3 * b * P h * R h + c * P h ^ 3) h

def flowSchwarz (P R T : ℝ → ℝ) (h : ℝ) : ℝ :=
  T h / P h - 3 / 2 * (R h / P h)^2

/-- Convert the quotient-derivative definition in (14) to the third-order
expression used in the height transport, at the same peak parameter. -/
theorem schwarz_as_jet (hP : Regular P t) :
    schwarz P t = flowSchwarz P (deriv P) (deriv (deriv P)) t := by
  have hp0 := hP.pos.ne'
  have hS := (hP.second.hasDerivAt.fun_div hP.first.hasDerivAt hp0).deriv
  unfold schwarz slope flowSchwarz
  rw [hS]
  field_simp
  ring

variable {R T : ℝ → ℝ} {h a b c : ℝ}

theorem slope_transport (v : Variation P R T h a b c) (hp : P h ≠ 0) :
    HasDerivAt (fun x => R x / P x) (b * P h) h := by
  convert! v.second.fun_div v.first hp using 1
  field_simp
  ring

/-- The local transport law for both height and ordinate flows. -/
theorem schwarz_transport (v : Variation P R T h a b c) (hp : P h ≠ 0) :
    HasDerivAt (flowSchwarz P R T) (c * P h ^ 2) h := by
  have H := (v.third.fun_div v.first hp).sub
    (((slope_transport v hp).pow 2).const_mul (3 / 2 : ℝ))
  convert! H using 1
  norm_num
  field_simp
  ring

/-- For the two height equations, substitute the opposite third derivatives
and the endpoint velocities AU and BV. This is the integrand in (15). -/
theorem lower_transport {R' T' : ℝ → ℝ} {k A B U V a' b' : ℝ}
    (vp : Variation P R T h a b (-3 * k / A^5))
    (vm : Variation Q R' T' h a' b' (3 * k / B^5))
    (hp : P h = A * U) (hq : Q h = B * V)
    (ha : 0 < A) (hb : 0 < B) (hu : 0 < U) (hv : 0 < V) :
    HasDerivAt (fun x => flowSchwarz P R T x - flowSchwarz Q R' T' x)
      (-3 * k * (U^2 / A^3 + V^2 / B^3)) h := by
  have hp0 : P h ≠ 0 := by rw [hp]; exact (mul_pos ha hu).ne'
  have hq0 : Q h ≠ 0 := by rw [hq]; exact (mul_pos hb hv).ne'
  convert! (schwarz_transport vp hp0).sub (schwarz_transport vm hq0) using 1
  rw [hp, hq]
  field_simp
  ring

/-- A two-variable version of the differential identity behind (15).
Here the first argument of each velocity is height and the second is peak.
The variation equations refer directly to the first two peak derivatives
of that velocity. -/
theorem Z_height_derivative {X Y : ℝ → ℝ → ℝ} {k A B U V a' b' : ℝ}
    (hx : ∀ᶠ x in 𝓝 h, Regular (X x) t)
    (hy : ∀ᶠ x in 𝓝 h, Regular (Y x) t)
    (vx : Variation (fun x => X x t) (fun x => deriv (X x) t)
      (fun x => deriv (deriv (X x)) t) h a b (-3 * k / A^5))
    (vy : Variation (fun x => Y x t) (fun x => deriv (Y x) t)
      (fun x => deriv (deriv (Y x)) t) h a' b' (3 * k / B^5))
    (hp : X h t = A * U) (hq : Y h t = B * V)
    (ha : 0 < A) (hb : 0 < B) (hu : 0 < U) (hv : 0 < V) :
    HasDerivAt (fun x => Z (X x) (Y x) t)
      (-3 * k * (U^2 / A^3 + V^2 / B^3)) h := by
  apply (lower_transport vx vy hp hq ha hb hu hv).congr_of_eventuallyEq
  filter_upwards [hx, hy] with x hxt hyt
  unfold Z
  rw [schwarz_as_jet hxt, schwarz_as_jet hyt]
  rfl

end

end Septic.Flow

/-!
Real-variable implications for Section 4. These are pointwise lemmas.
The letters naming integrals are scalar inputs. In particular, the
Tonelli step and the construction of the two arcs are not assumed to be
part of the results below.
-/

namespace Septic.Bridge

/-- Pointwise form of (19). Here a,b,u,w are A,B,U,V, respectively.
The integrals of U,V,qV and q-delta on [h,s] are iU,iV,iQV,iR.
The two input estimates are the endpoint inequality at s and the
integrated lower bound (q-delta)V >= v(q-delta). -/
theorem bridge {a b u w v δ bs iU iV iQV iR : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (hw : v ≤ w)
    (hEnd : δ * iU < bs) (hBV : b * w = bs + iQV)
    (hRest : δ*iV + v*iR ≤ iQV) :
    v*δ*(iU+iV) + v^2*iR < a*u^2 + b*w^2 := by
  have hw0 := lt_of_lt_of_le hv hw
  have h := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hEnd hRest) hv
  have hh := mul_le_mul_of_nonneg_right hw (mul_pos hb hw0).le
  have hp := mul_pos ha (mul_pos hu hu)
  rw [← hBV] at h
  linarith only [h, hh, hp]

/-- Either the integration stops at the peak or the extra term vanishes. -/
theorem cut {δ Kcut K : ℝ} (h : Kcut = K ∨ δ = 0) : δ*Kcut = δ*K := by
  rcases h with h | h <;> simp [h]

/-- The exact square identity in (20). -/
theorem square (p v δ I K : ℝ) :
    v*δ*K + (v^2*(p-δ)^2)/2 - p*v*I + I^2/2 =
    v*δ*(K-I) + (I-v*(p-δ))^2/2 := by ring

/-- Conditional on the two integral bounds in the text, (20) follows
even off the stationary set and including the zero-delta case. -/
theorem eq20 {p v δ I K T Zd : ℝ}
    (cost : T - p*v*I + I^2/2 < Zd)
    (high : v*δ*K + (v^2*(p-δ)^2)/2 < T) :
    v*δ*(K-I) + (I-v*(p-δ))^2/2 < Zd := by
  rw [← square]
  linarith only [cost, high]

/-- Stronger inequality of the revised manuscript for all t > m.
No assumption that K>I, Z>0 or L_t=0 is made. -/
theorem weighted {p v δ I K T Zd Z H₂ Lt : ℝ}
    (nonneg : 0 ≤ v*δ) (h₂ : 0 < H₂)
    (transport : Z = Zd + 3*H₂)
    (split : 0 < K-I-Lt)
    (cost : T - p*v*I + I^2/2 < Zd)
    (high : v*δ*K + (v^2*(p-δ)^2)/2 < T) :
    0 < Z-v*δ*Lt := by
  have hsq := eq20 cost high
  have hpos := mul_nonneg nonneg split.le
  linarith only [hsq, hpos, transport, h₂, sq_nonneg (I-v*(p-δ))]

/-- At a stationary point (14) implies positive second derivative
when the bounds proved for the upper and lower integrals hold. -/
theorem minimum {p v δ I K T Zd Z H₂ Lt Ltt logProductDeriv : ℝ}
    (nonneg : 0 ≤ v*δ) (h₂ : 0 < H₂)
    (transport : Z = Zd + 3*H₂)
    (split : 0 < K-I-Lt)
    (cost : T - p*v*I + I^2/2 < Zd)
    (high : v*δ*K + (v^2*(p-δ)^2)/2 < T)
    (eq14 : Z = Ltt - Lt*logProductDeriv/2)
    (stat : Lt = 0) : 0 < Ltt := by
  have h := weighted nonneg h₂ transport split cost high
  simpa [eq14, stat] using h

end Septic.Bridge

/-!
# The counting argument for the septic problem

On an interval `I` assume continuity of D and L, a cutoff for the roots
of L, and continuity of L' and the stationary-point implication beyond it.
The displacement count also requires the vanishing implications in
`Transfer`, or just the first one for distinct roots. Deriving those
implications from the exponential identity is external to this file.
All derivatives are ordinary real derivatives in the peak coordinate.

For at most three zeros it is enough to rule out every ordered selection of
four, allowing repetitions. A block of length k means vanishing through
derivative k - 1. This formulation works for infinite sets and flat zeros too.
-/

open Set Filter
open scoped Topology

namespace Septic.Count

variable {I : Set ℝ} {L D B f : ℝ → ℝ} {a b c d x y z : ℝ}

/-- Every stationary point is an upward crossing of the derivative.
Take the first subsequent root after some positive value of the derivative.
Negativity just before that root would force a still earlier one. -/
theorem stationary_unique (hI : I.OrdConnected) (hc : ContinuousOn (deriv L) I)
    (hpos : ∀ t ∈ I, deriv L t = 0 → 0 < deriv (deriv L) t)
    (ha : a ∈ I) (hb : b ∈ I) (za : deriv L a = 0) (zb : deriv L b = 0)
    (hab : a < b) : False := by
  have right := deriv_pos_right_of_sign_deriv (f := L) (x₀ := a)
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos (hpos a ha za) za))
  obtain ⟨u, hu, hpu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and right).exists
  have hui : u ∈ I := hI.out ha hb (Ioo_subset_Icc_self hu)
  have sub := hI.out hui hb
  have compact : IsCompact (Icc u b ∩ deriv L ⁻¹' {0}) := by
    exact isCompact_Icc.of_isClosed_subset
      ((hc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨w, hw, hmin⟩ := compact.exists_isLeast ⟨b, ⟨hu.2.le, le_rfl⟩, zb⟩
  have zw : deriv L w = 0 := hw.2
  have hwi := sub hw.1
  have huw : u < w := hw.1.1.lt_of_ne (fun eq => hpu.ne' (eq ▸ zw))
  have left := deriv_neg_left_of_sign_deriv (f := L) (x₀ := w)
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos (hpos w hwi zw) zw))
  obtain ⟨v, hv, hnv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT huw)).and left).exists
  have hvi : v ∈ I := hI.out hui hwi (Ioo_subset_Icc_self hv)
  obtain ⟨t, ht, zt⟩ := intermediate_value_Icc' hv.1.le (hc.mono (hI.out hui hvi))
    (show (0 : ℝ) ∈ Icc (deriv L v) (deriv L u) from ⟨hnv.le, hpu.le⟩)
  have htw := ht.2.trans_lt hv.2
  exact htw.not_ge (hmin (show t ∈ Icc u b ∩ deriv L ⁻¹' {0} from
    ⟨⟨ht.1, htw.le.trans hw.1.2⟩, zt⟩))

/-- Two roots, possibly one root of order at least two. -/
structure Two (f : ℝ → ℝ) (I : Set ℝ) (a b : ℝ) : Prop where
  lo : a ∈ I
  hi : b ∈ I
  le : a ≤ b
  za : f a = 0
  zb : f b = 0
  twice : a = b → deriv f a = 0

/-- Every repeated block requires the corresponding higher derivative. -/
structure Three (f : ℝ → ℝ) (I : Set ℝ) (a b c : ℝ) : Prop where
  ab : Two f I a b
  bc : Two f I b c
  thrice : a = c → deriv (deriv f) a = 0

structure Four (f : ℝ → ℝ) (I : Set ℝ) (a b c d : ℝ) : Prop where
  abc : Three f I a b c
  bcd : Three f I b c d
  four : a = d → deriv (deriv (deriv f)) a = 0

/-- The root obtained from a pair is strictly interior unless they coincide. -/
structure Mid (f : ℝ → ℝ) (I : Set ℝ) (a b x : ℝ) : Prop where
  mem : x ∈ I
  zero : deriv f x = 0
  left : a ≤ x
  right : x ≤ b
  strict : a < b → a < x ∧ x < b

theorem Two.rolle (p : Two f I a b) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ∃ x, Mid f I a b x := by
  rcases p.le.eq_or_lt with h | h
  · exact ⟨a, p.lo, p.twice h, le_rfl, p.le, fun k => (k.ne h).elim⟩
  · have hs := hI.out p.lo p.hi
    obtain ⟨x, hx, zx⟩ := exists_deriv_eq_zero h (hf.mono hs) (p.za.trans p.zb.symm)
    exact ⟨x, hs (Ioo_subset_Icc_self hx), zx, hx.1.le, hx.2.le, fun _ => hx⟩

theorem Mid.collapse (p : Mid f I a b x) (q : Mid f I b c y)
    (h : x = y) : a = x ∧ a = c := by
  have hxb := p.right.antisymm (h.symm ▸ q.left)
  have hby := hxb.symm.trans h
  have hab := (p.left.trans p.right).eq_or_lt.resolve_right
    (fun k => (p.strict k).2.ne hxb)
  have hbc := (q.left.trans q.right).eq_or_lt.resolve_right
    (fun k => (q.strict k).1.ne hby)
  exact ⟨hab.trans hxb.symm, hab.trans hbc⟩

theorem Three.middle (r : Three f I a b c) (p : Mid f I a b x) (q : Mid f I b c y) :
    Two (deriv f) I x y := by
  refine ⟨p.mem, q.mem, p.right.trans q.left, p.zero, q.zero, ?_⟩
  intro h
  obtain ⟨hax, hac⟩ := p.collapse q h
  rw [← hax]
  exact r.thrice hac

theorem Three.rolle (r : Three f I a b c) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ∃ x y, Two (deriv f) I x y := by
  obtain ⟨x, p⟩ := r.ab.rolle hI hf
  obtain ⟨y, q⟩ := r.bc.rolle hI hf
  exact ⟨x, y, r.middle p q⟩

theorem Four.rolle (r : Four f I a b c d) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ∃ x y z, Three (deriv f) I x y z := by
  obtain ⟨x, p⟩ := r.abc.ab.rolle hI hf
  obtain ⟨y, q⟩ := r.abc.bc.rolle hI hf
  obtain ⟨z, s⟩ := r.bcd.bc.rolle hI hf
  have xy := r.abc.middle p q
  have yz := r.bcd.middle q s
  refine ⟨x, y, z, xy, yz, ?_⟩
  intro hxz
  have hxy := xy.le.antisymm (yz.le.trans hxz.ge)
  obtain ⟨hax, hac⟩ := p.collapse q hxy
  obtain ⟨hby, hbd⟩ := q.collapse s (hxy.symm.trans hxz)
  rw [← hax]
  exact r.four (((hax.trans hxy).trans hby.symm).trans hbd)

/-- The interval before the cutoff need only be free of roots of L.
No restriction is imposed on its stationary points. -/
theorem at_most_two (hI : I.OrdConnected) (hc : ContinuousOn L I)
    (hd : ContinuousOn (deriv L) (I ∩ Ioi d))
    (hcut : ∀ t ∈ I, L t = 0 → d < t)
    (hpos : ∀ t ∈ I ∩ Ioi d, deriv L t = 0 → 0 < deriv (deriv L) t)
    (r : Three L I a b c) : False := by
  have hs : (I ∩ Ioi d).OrdConnected := hI.inter ordConnected_Ioi
  have lift : ∀ {u v}, Two L I u v → Two L (I ∩ Ioi d) u v := by
    intro u v h
    exact ⟨⟨h.lo, hcut u h.lo h.za⟩, ⟨h.hi, hcut v h.hi h.zb⟩,
      h.le, h.za, h.zb, h.twice⟩
  have rr : Three L (I ∩ Ioi d) a b c := ⟨lift r.ab, lift r.bc, r.thrice⟩
  obtain ⟨u, v, p⟩ := rr.rolle hs (hc.mono inter_subset_left)
  rcases p.le.eq_or_lt with h | h
  · exact (hpos u p.lo p.za).ne' (p.twice h)
  · exact stationary_unique hs hd hpos p.lo p.hi p.za p.zb h

/-- The required direction of the local vanishing-order comparison.
For the half-orbit application this is supplied by differentiating
D' = (BV) (exp L - 1) twice, with BV nonzero. -/
structure Transfer (D L : ℝ → ℝ) (I : Set ℝ) : Prop where
  one : ∀ t ∈ I, deriv D t = 0 → L t = 0
  two : ∀ t ∈ I, deriv D t = 0 → deriv (deriv D) t = 0 → deriv L t = 0
  three : ∀ t ∈ I, deriv D t = 0 → deriv (deriv D) t = 0 →
    deriv (deriv (deriv D)) t = 0 → deriv (deriv L) t = 0

theorem Transfer.pair (h : Transfer D L I) (p : Two (deriv D) I a b) :
    Two L I a b :=
  ⟨p.lo, p.hi, p.le, h.one a p.lo p.za, h.one b p.hi p.zb,
    fun he => h.two a p.lo p.za (p.twice he)⟩

theorem Transfer.triple (h : Transfer D L I) (p : Three (deriv D) I a b c) :
    Three L I a b c := by
  refine ⟨h.pair p.ab, h.pair p.bc, ?_⟩
  intro he
  have hab := p.ab.le.antisymm (p.bc.le.trans he.ge)
  exact h.three a p.ab.lo p.ab.za (p.ab.twice hab) (p.thrice he)

/-- No four roots of D, allowing any multiplicities. -/
theorem at_most_three {s : ℝ} (hI : I.OrdConnected) (hD : ContinuousOn D I)
    (hc : ContinuousOn L I) (hd : ContinuousOn (deriv L) (I ∩ Ioi s))
    (hcut : ∀ t ∈ I, L t = 0 → s < t)
    (hpos : ∀ t ∈ I ∩ Ioi s, deriv L t = 0 → 0 < deriv (deriv L) t)
    (h : Transfer D L I) (r : Four D I a b c d) : False := by
  obtain ⟨u, v, w, p⟩ := r.rolle hI hD
  exact at_most_two hI hc hd hcut hpos (h.triple p)

/-- The two-turn case needs only that L have at most one simple root. -/
theorem at_most_two_displacement (hI : I.OrdConnected) (hD : ContinuousOn D I)
    (hs : ∀ u v, Two L I u v → False) (h : Transfer D L I)
    (r : Three D I a b c) : False := by
  obtain ⟨u, v, p⟩ := r.rolle hI hD
  exact hs u v (h.pair p)

/-- For distinct roots the second and third transfer conditions are unnecessary. -/
theorem distinct_bound {s : ℝ} (hI : I.OrdConnected) (hD : ContinuousOn D I)
    (hc : ContinuousOn L I) (hd : ContinuousOn (deriv L) (I ∩ Ioi s))
    (hcut : ∀ t ∈ I, L t = 0 → s < t)
    (hpos : ∀ t ∈ I ∩ Ioi s, deriv L t = 0 → 0 < deriv (deriv L) t)
    (h : ∀ t ∈ I, deriv D t = 0 → L t = 0)
    (ha : a ∈ I) (hb : b ∈ I) (hc' : c ∈ I) (hd' : d ∈ I)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (za : D a = 0) (zb : D b = 0) (zc : D c = 0) (zd : D d = 0) : False := by
  obtain ⟨u, hu, zu⟩ := exists_deriv_eq_zero hab (hD.mono (hI.out ha hb)) (za.trans zb.symm)
  obtain ⟨v, hv, zv⟩ := exists_deriv_eq_zero hbc (hD.mono (hI.out hb hc')) (zb.trans zc.symm)
  obtain ⟨w, hw, zw⟩ := exists_deriv_eq_zero hcd (hD.mono (hI.out hc' hd')) (zc.trans zd.symm)
  have ui := hI.out ha hb (Ioo_subset_Icc_self hu)
  have vi := hI.out hb hc' (Ioo_subset_Icc_self hv)
  have wi := hI.out hc' hd' (Ioo_subset_Icc_self hw)
  have uv := hu.2.trans hv.1
  have vw := hv.2.trans hw.1
  exact at_most_two (a := u) (b := v) (c := w) hI hc hd hcut hpos
    ⟨⟨ui, vi, uv.le, h u ui zu, h v vi zv, fun e => (uv.ne e).elim⟩,
      ⟨vi, wi, vw.le, h v vi zv, h w wi zw, fun e => (vw.ne e).elim⟩,
      fun e => ((uv.trans vw).ne e).elim⟩

end Septic.Count

open Set Filter
open scoped Topology

namespace Septic.Count

/-- The exponential identity preserves the first three vanishing conditions.
The argument uses only openness, so the domain may have several components.
All differentiability assumptions here concern the peak coordinate. -/
theorem transfer_of_exp_identity {I : Set ℝ} {B D L : ℝ → ℝ}
    (hI : IsOpen I) (hn : ∀ x ∈ I, B x ≠ 0)
    (hB : ∀ x ∈ I, DifferentiableAt ℝ B x)
    (hB' : ∀ x ∈ I, DifferentiableAt ℝ (deriv B) x)
    (hL : ∀ x ∈ I, DifferentiableAt ℝ L x)
    (hL' : ∀ x ∈ I, DifferentiableAt ℝ (deriv L) x)
    (key : ∀ x ∈ I, deriv D x = B x * (Real.exp (L x) - 1)) :
    Transfer D L I := by
  have hzero : ∀ x ∈ I, deriv D x = 0 → L x = 0 := by
    intro x hx z
    rw [key x hx] at z
    have e : Real.exp (L x) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (hn x hx))
    simpa only [Real.log_exp, Real.log_one] using congrArg Real.log e
  have hsecond : ∀ x ∈ I, deriv (deriv D) x =
      deriv B x * (Real.exp (L x) - 1) + B x * (Real.exp (L x) * deriv L x) := by
    intro x hx
    have he : deriv D =ᶠ[𝓝 x] B * (fun t => Real.exp (L t) - 1) := by
      filter_upwards [hI.mem_nhds hx] with t ht
      exact key t ht
    rw [he.deriv_eq]
    exact ((hB x hx).hasDerivAt.mul ((hL x hx).hasDerivAt.exp.sub_const 1)).deriv
  have hone : ∀ x ∈ I, deriv D x = 0 → deriv (deriv D) x = 0 → deriv L x = 0 := by
    intro x hx z z'
    rw [hsecond x hx] at z'
    have hm : B x * deriv L x = 0 := by
      simpa only [hzero x hx z, Real.exp_zero, sub_self, mul_zero, zero_add, one_mul] using z'
    exact (mul_eq_zero.mp hm).resolve_left (hn x hx)
  refine ⟨hzero, hone, ?_⟩
  intro x hx z z' z''
  have he : deriv (deriv D) =ᶠ[𝓝 x]
      (deriv B * (fun t => Real.exp (L t) - 1)) +
      (B * ((fun t => Real.exp (L t)) * deriv L)) := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact hsecond t ht
  have hex := (hL x hx).hasDerivAt.exp
  have hp := (hB' x hx).hasDerivAt.mul (hex.sub_const 1)
  have hq := (hB x hx).hasDerivAt.mul (hex.mul (hL' x hx).hasDerivAt)
  rw [he.deriv_eq, (hp.add hq).deriv] at z''
  have hm : B x * deriv (deriv L) x = 0 := by
    simpa only [Pi.mul_apply, hzero x hx z, hone x hx z z', Real.exp_zero,
      sub_self, mul_zero, zero_mul, one_mul, zero_add, add_zero] using z''
  exact (mul_eq_zero.mp hm).resolve_left (hn x hx)

end Septic.Count

open Set
namespace Septic

/-- Abstract data at a transverse peak above m. Each field names a separate
input from the arc estimates. It is not a theorem that they hold for the ODE. -/
structure Inputs (z l : ℝ) where
  p : ℝ
  v : ℝ
  δ : ℝ
  I : ℝ
  K : ℝ
  T : ℝ
  Zd : ℝ
  H₂ : ℝ
  nonneg : 0 ≤ v * δ
  paired : 0 < H₂
  transport : z = Zd + 3 * H₂
  split : 0 < K - I - l
  cost : T - p*v*I + I^2/2 < Zd
  high : v*δ*K + v^2*(p-δ)^2/2 < T

/-- Conditional reduction for the three-turn case. P and Q denote the
velocities AU and BV. The theorem excludes any ordered list of four
zeros of the displacement with repetitions counted by derivatives.
The cutoff, regularity, signs before m, and integral estimates are
hypotheses. In particular this is not an ODE existence theorem. -/
theorem conditional_bound {J : Set ℝ} {P Q D : ℝ → ℝ} {s m a b c d : ℝ}
    (hj : J.OrdConnected) (ho : IsOpen J) (hd : ContinuousOn D J)
    (hp : ∀ t ∈ J, Flow.Regular P t)
    (hq : ∀ t ∈ J, Flow.Regular Q t)
    (key : ∀ t ∈ J, deriv D t = P t - Q t)
    (cutoff : ∀ t ∈ J, Flow.ratioLog P Q t = 0 → s < t)
    (early : ∀ t ∈ J, s < t → t ≤ m → deriv (Flow.ratioLog P Q) t < 0)
    (arc : ∀ t ∈ J, m < t → Inputs (Flow.Z P Q t) (deriv (Flow.ratioLog P Q) t))
    (roots : Count.Four D J a b c d) : False := by
  have hL : ∀ t ∈ J, DifferentiableAt ℝ (Flow.ratioLog P Q) t := by
    intro t ht
    exact (Flow.ratioLog_derivative (hp t ht).first (hq t ht).first
      (hp t ht).pos.ne' (hq t ht).pos.ne').differentiableAt
  have hL' : ∀ t ∈ J, DifferentiableAt ℝ (deriv (Flow.ratioLog P Q)) t := by
    intro t ht
    exact (Flow.ratioLog_second (hp t ht) (hq t ht)).differentiableAt
  have hexp : ∀ t ∈ J, deriv D t = Q t * (Real.exp (Flow.ratioLog P Q t) - 1) := by
    intro t ht
    rw [key t ht, Flow.ratioLog, Real.exp_log (div_pos (hp t ht).pos (hq t ht).pos)]
    have h0 := (hq t ht).pos.ne'
    field_simp
  have tr := Count.transfer_of_exp_identity ho (fun t ht => (hq t ht).pos.ne')
    (fun t ht => (hq t ht).first) (fun t ht => (hq t ht).second) hL hL' hexp
  apply Count.at_most_three hj hd (fun t ht => (hL t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hL' t ht.1).continuousAt.continuousWithinAt) cutoff _ tr roots
  intro t ht stat
  rcases le_or_gt t m with h | h
  · exact ((early t ht.1 ht.2 h).ne stat).elim
  · let E := arc t ht.1 h
    exact Bridge.minimum E.nonneg E.paired E.transport E.split E.cost E.high
      (Flow.schwarz_difference (hp t ht.1) (hq t ht.1)) stat

end Septic

end

/-! Section 4. The cost on the compact interval from d to m.
Here dq, dV and dJ denote derivatives with respect to height.
The primitive is constructed as an interval integral. -/

open MeasureTheory Set

public section
namespace Septic.Cost

variable {d m : ℝ}

/-- The upper bound comes from the monotonicity of g minus the primitive of f. -/
theorem integral_weight_le {f g dg : ℝ → ℝ} (hdm : d ≤ m)
    (hf : ContinuousOn f (Icc d m)) (hg : ContinuousOn g (Icc d m))
    (hder : ∀ x ∈ Ioo d m, HasDerivAt g (dg x) x)
    (hdom : ∀ x ∈ Ioo d m, f x ≤ dg x)
    (hpos : ∀ x ∈ Icc d m, 0 ≤ f x) :
    (∫ x in d..m, g x * f x) ≤
      g m * (∫ x in d..m, f x) - (∫ x in d..m, f x) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun x => ∫ y in d..x, f y
  have hF : ContinuousOn F (Icc d m) := by
    rw [← uIcc_of_le hdm]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc hdm) left_mem_uIcc
  have hF' : ∀ x ∈ Ioo d m, HasDerivAt F (f x) x := by
    intro x hx
    refine intervalIntegral.integral_hasDerivAt_right (a := d) (b := x) (f := f) ?_ ?_ ?_
    · exact (hf.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmono : MonotoneOn (fun x => g x - F x) (Icc d m) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => dg x - f x)
      (convex_Icc d m) (hg.sub hF)
    · rw [interior_Icc]
      exact fun x hx => ((hder x hx).sub (hF' x hx)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => sub_nonneg.mpr (hdom x hx)
  let c := g m - F m
  have hbound (x : ℝ) (hx : x ∈ Icc d m) : g x ≤ c + F x :=
    sub_le_iff_le_add.mp (hmono hx (right_mem_Icc.mpr hdm) hx.2)
  let P : ℝ → ℝ := fun x => c * F x + F x * F x / 2
  have hP : ContinuousOn P (Icc d m) :=
    (continuousOn_const.mul hF).add ((hF.mul hF).div_const 2)
  have hP' : ∀ x ∈ Ioo d m, HasDerivAt P ((c + F x) * f x) x := by
    intro x hx
    have h := hF' x hx
    rw [show (c + F x) * f x = c * f x + (f x * F x + F x * f x) / 2 by ring]
    exact (h.const_mul c).add ((h.mul h).div_const 2)
  have hi : IntervalIntegrable (fun x => (c + F x) * f x) volume d m :=
    ((continuousOn_const.add hF).mul hf).intervalIntegrable_of_Icc hdm
  calc
    _ ≤ ∫ x in d..m, (c + F x) * f x :=
      intervalIntegral.integral_mono_on hdm ((hg.mul hf).intervalIntegrable_of_Icc hdm)
        hi (fun x hx => mul_le_mul_of_nonneg_right (hbound x hx) (hpos x hx))
    _ = P m - P d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdm hP hP' hi
    _ = _ := by
      have hzero : F d = 0 := intervalIntegral.integral_same
      change P m - P d = g m * F m - F m ^ 2 / 2
      dsimp only [P, c]
      rw [hzero]
      ring

variable {q dq V dV : ℝ → ℝ}

/-- Apply the primitive bound with f = q' V, g = q V and g' - f = q V'. -/
theorem integral_cost_le (hdm : d ≤ m)
    (hq : ContinuousOn q (Icc d m)) (hdq : ContinuousOn dq (Icc d m))
    (hV : ContinuousOn V (Icc d m))
    (hq' : ∀ x ∈ Ioo d m, HasDerivAt q (dq x) x)
    (hV' : ∀ x ∈ Ioo d m, HasDerivAt V (dV x) x)
    (hq0 : ∀ x ∈ Ioo d m, 0 ≤ q x)
    (hdV0 : ∀ x ∈ Ioo d m, 0 ≤ dV x)
    (hdq0 : ∀ x ∈ Icc d m, 0 ≤ dq x)
    (hV0 : ∀ x ∈ Icc d m, 0 ≤ V x) :
    (∫ x in d..m, dq x * q x * V x ^ 2) ≤
      q m * V m * (∫ x in d..m, dq x * V x) - (∫ x in d..m, dq x * V x) ^ 2 / 2 := by
  have heq : (fun x => dq x * q x * V x ^ 2) =
      (fun x => (q x * V x) * (dq x * V x)) := by
    funext x
    ring
  rw [heq]
  exact integral_weight_le (dg := fun x => dq x * V x + q x * dV x)
    hdm (hdq.mul hV) (hq.mul hV)
    (fun x hx => (hq' x hx).mul (hV' x hx))
    (fun x hx => le_add_of_nonneg_right (mul_nonneg (hq0 x hx) (hdV0 x hx)))
    (fun x hx => mul_nonneg (hdq0 x hx) (hV0 x hx))

/-- The formula for J_h implies the strict pointwise comparison. -/
theorem J_lower {a b u w r j : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) (hr : 0 ≤ r)
    (hj : j = (1 / a + r) * u ^ 2 + (1 / b - r) * w ^ 2) :
    -(r * w ^ 2) < j := by
  have h₁ := mul_nonneg (add_nonneg (one_div_pos.mpr ha).le hr) (sq_nonneg u)
  have h₂ := mul_pos (one_div_pos.mpr hb) (pow_pos hw 2)
  linarith only [h₁, h₂, hj]

/-- Split the high-interval formula at m and integrate by parts.
Here dq = -k' and ddk = k''. The tail can be improper at t. -/
theorem split_cost {t Z : ℝ} {ddk J dJ : ℝ → ℝ} (hdm : d ≤ m)
    (hdq : ContinuousOn dq (Icc d m)) (hJ : ContinuousOn J (Icc d m))
    (hddk : ContinuousOn ddk (Icc d m)) (hdJ : ContinuousOn dJ (Icc d m))
    (hdq' : ∀ x ∈ Ioo d m, HasDerivAt dq (-ddk x) x)
    (hJ' : ∀ x ∈ Ioo d m, HasDerivAt J (dJ x) x)
    (hm : dq m = 0)
    (htail : IntervalIntegrable (fun x => ddk x * J x) volume m t)
    (hZ : Z = -(dq d * J d) + ∫ x in d..t, ddk x * J x) :
    Z = (∫ x in m..t, ddk x * J x) + ∫ x in d..m, dq x * dJ x := by
  have hi : IntervalIntegrable (fun x => ddk x * J x) volume d m :=
    (hddk.mul hJ).intervalIntegrable_of_Icc hdm
  have hj : IntervalIntegrable (fun x => dq x * dJ x) volume d m :=
    (hdq.mul hdJ).intervalIntegrable_of_Icc hdm
  have hprod : ∀ x ∈ Ioo d m,
      HasDerivAt (fun y => dq y * J y) (dq x * dJ x - ddk x * J x) x := by
    intro x hx
    rw [show dq x * dJ x - ddk x * J x = -ddk x * J x + dq x * dJ x by ring]
    exact (hdq' x hx).mul (hJ' x hx)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdm
    (hdq.mul hJ) hprod (hj.sub hi)
  change (∫ x in d..m, dq x * dJ x - ddk x * J x) = dq m * J m - dq d * J d at hftc
  rw [intervalIntegral.integral_sub hj hi, hm, zero_mul] at hftc
  rw [← intervalIntegral.integral_add_adjacent_intervals hi htail] at hZ
  linarith only [hZ, hftc]

/-- The strict estimate for Z after the integration by parts in Section 4. -/
theorem cost_strict {dJ : ℝ → ℝ} {T Z : ℝ} (hdm : d < m)
    (hq : ContinuousOn q (Icc d m)) (hdq : ContinuousOn dq (Icc d m))
    (hV : ContinuousOn V (Icc d m)) (hdJ : ContinuousOn dJ (Icc d m))
    (hq' : ∀ x ∈ Ioo d m, HasDerivAt q (dq x) x)
    (hV' : ∀ x ∈ Ioo d m, HasDerivAt V (dV x) x)
    (hq0 : ∀ x ∈ Ioo d m, 0 ≤ q x)
    (hdV0 : ∀ x ∈ Ioo d m, 0 ≤ dV x)
    (hdq0 : ∀ x ∈ Icc d m, 0 ≤ dq x)
    (hdqpos : ∀ x ∈ Ioo d m, 0 < dq x)
    (hV0 : ∀ x ∈ Icc d m, 0 ≤ V x)
    (hJ : ∀ x ∈ Icc d m, -(q x * V x ^ 2) < dJ x)
    (hZ : Z = T + ∫ x in d..m, dq x * dJ x) :
    T - q m * V m * (∫ x in d..m, dq x * V x) +
      (∫ x in d..m, dq x * V x) ^ 2 / 2 < Z := by
  have hcost := integral_cost_le hdm.le hq hdq hV hq' hV' hq0 hdV0 hdq0 hV0
  have hlt : (∫ x in d..m, -(dq x * q x * V x ^ 2)) < ∫ x in d..m, dq x * dJ x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hdm (((hdq.mul hq).mul (hV.pow 2)).neg) (hdq.mul hdJ)
    · intro x hx
      have hx' := Ioc_subset_Icc_self hx
      rw [mul_assoc, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (hJ x hx').le (hdq0 x hx')
    · obtain ⟨x, hdx, hxm⟩ := exists_between hdm
      have hx : x ∈ Icc d m := ⟨hdx.le, hxm.le⟩
      refine ⟨x, hx, ?_⟩
      rw [mul_assoc, ← mul_neg]
      exact mul_lt_mul_of_pos_left (hJ x hx) (hdqpos x ⟨hdx, hxm⟩)
  rw [intervalIntegral.integral_neg] at hlt
  linarith only [hZ, hlt, hcost]

end Septic.Cost


end

/-! Section 4. The high interval. The endpoint s can be the peak.
The function R represents U + V, w represents k' and dw represents k''.
Continuity of R is required only on the open interval. -/

open MeasureTheory Set

public section
namespace Septic.High

variable {m s t : ℝ} {w dw q J R : ℝ → ℝ}

/-- The integral comparison used in the pointwise bridge, valid also at the peak. -/
theorem bridge_rest {V : ℝ → ℝ} {v : ℝ} (hms : m ≤ s)
    (hq : ContinuousOn q (Icc m s)) (hV : IntervalIntegrable V volume m s)
    (hmin : ∀ x ∈ Ioo m s, q s ≤ q x) (hlo : ∀ x ∈ Ioo m s, v ≤ V x) :
    q s * (∫ x in m..s, V x) + v * (∫ x in m..s, q x - q s) ≤
      ∫ x in m..s, q x * V x := by
  have hi : IntervalIntegrable (fun x => q x - q s) volume m s :=
    (hq.sub continuousOn_const).intervalIntegrable_of_Icc hms
  have hj : IntervalIntegrable (fun x => q x * V x) volume m s :=
    hV.continuousOn_mul (by rw [uIcc_of_le hms]; exact hq)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hV.const_mul (q s)) (hi.const_mul v)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hms
    ((hV.const_mul (q s)).add (hi.const_mul v)) hj
  intro x hx
  linarith only [mul_nonneg (sub_nonneg.mpr (hmin x hx)) (sub_nonneg.mpr (hlo x hx))]

/-- The triangular integral identity via the derivative of w(x) ∫ₓˢ f.
The integral of the positive difference gives strict comparison. -/
theorem weighted_strict {f : ℝ → ℝ} (hms : m < s)
    (hw : ContinuousOn w (Icc m s)) (hdw : ContinuousOn dw (Icc m s))
    (hw' : ∀ x ∈ Ioo m s, HasDerivAt w (dw x) x) (hm : w m = 0)
    (hdwpos : ∀ x ∈ Ioo m s, 0 < dw x)
    (hf : IntervalIntegrable f volume m s) (hfc : ContinuousOn f (Ioo m s))
    (hJ : IntervalIntegrable (fun x => dw x * J x) volume m s)
    (hbridge : ∀ x ∈ Ioo m s, (∫ y in x..s, f y) < J x) :
    (∫ x in m..s, w x * f x) < ∫ x in m..s, dw x * J x := by
  let F : ℝ → ℝ := fun x => ∫ y in x..s, f y
  have hF : ContinuousOn F (Icc m s) := by
    rw [← uIcc_of_le hms.le]
    dsimp only [F]
    simp_rw [intervalIntegral.integral_symm s]
    exact (intervalIntegral.continuousOn_primitive_interval' hf right_mem_uIcc).neg
  have hF' : ∀ x ∈ Ioo m s, HasDerivAt F (-f x) x := by
    intro x hx
    refine intervalIntegral.integral_hasDerivAt_left (a := x) (b := s) (f := f) ?_ ?_ ?_
    · apply hf.mono_set
      rw [uIcc_of_le hx.2.le, uIcc_of_le hms.le]
      exact Icc_subset_Icc hx.1.le le_rfl
    · exact hfc.stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hfc.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hA : IntervalIntegrable (fun x => dw x * F x) volume m s :=
    (hdw.mul hF).intervalIntegrable_of_Icc hms.le
  have hB : IntervalIntegrable (fun x => w x * f x) volume m s :=
    hf.continuousOn_mul (by rw [uIcc_of_le hms.le]; exact hw)
  have hp : ∀ x ∈ Ioo m s,
      HasDerivAt (fun y => w y * F y) (dw x * F x - w x * f x) x := by
    intro x hx
    rw [sub_eq_add_neg, ← mul_neg]
    exact (hw' x hx).mul (hF' x hx)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hms.le
    (hw.mul hF) hp (hA.sub hB)
  change (∫ x in m..s, dw x * F x - w x * f x) = w s * F s - w m * F m at hftc
  have hs : F s = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_sub hA hB, hm, hs, mul_zero, zero_mul, sub_zero] at hftc
  rw [← sub_eq_zero.mp hftc, ← sub_pos, ← intervalIntegral.integral_sub hJ hA]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hJ.sub hA)
    (fun x hx => sub_pos.mpr (mul_lt_mul_of_pos_left (hbridge x hx) (hdwpos x hx))) hms

/-- Antiderivative of k' (q - δ) where q' = -k' and δ = q(s). -/
theorem square_integral (hms : m ≤ s)
    (hw : ContinuousOn w (Icc m s)) (hq : ContinuousOn q (Icc m s))
    (hq' : ∀ x ∈ Ioo m s, HasDerivAt q (-w x) x) :
    (∫ x in m..s, w x * (q x - q s)) = (q m - q s) ^ 2 / 2 := by
  let Q : ℝ → ℝ := fun x => q x - q s
  have hQ : ContinuousOn Q (Icc m s) := hq.sub continuousOn_const
  let P : ℝ → ℝ := fun x => -(Q x * Q x / 2)
  have hP : ContinuousOn P (Icc m s) := ((hQ.mul hQ).div_const 2).neg
  have hp : ∀ x ∈ Ioo m s, HasDerivAt P (w x * Q x) x := by
    intro x hx
    have h : HasDerivAt Q (-w x) x := (hq' x hx).sub_const (q s)
    rw [show w x * Q x = -((-w x * Q x + Q x * -w x) / 2) by ring]
    exact ((h.mul h).div_const 2).neg
  calc
    _ = P s - P m := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hms
      hP hp ((hw.mul hQ).intervalIntegrable_of_Icc hms)
    _ = _ := by dsimp only [P, Q]; ring

/-- Integrate the bridge estimate on (m,s). If s < t the cutoff value q(s)
is zero. The omitted part of the integral defining T need only be nonnegative. -/
theorem high_bound (v : ℝ) (hms : m < s) (hst : s ≤ t)
    (hw : ContinuousOn w (Icc m s)) (hdw : ContinuousOn dw (Icc m s))
    (hw' : ∀ x ∈ Ioo m s, HasDerivAt w (dw x) x) (hm : w m = 0)
    (hdwpos : ∀ x ∈ Ioo m s, 0 < dw x)
    (hq : ContinuousOn q (Icc m s))
    (hq' : ∀ x ∈ Ioo m s, HasDerivAt q (-w x) x)
    (hR : IntervalIntegrable R volume m s) (hRc : ContinuousOn R (Ioo m s))
    (hJ : IntervalIntegrable (fun x => dw x * J x) volume m t)
    (htail : ∀ x ∈ Ioo s t, 0 ≤ dw x * J x)
    (hcut : s = t ∨ q s = 0)
    (hbridge : ∀ x ∈ Ioo m s, v * q s * (∫ y in x..s, R y) +
        v ^ 2 * (∫ y in x..s, q y - q s) < J x) :
    v * q s * (∫ x in m..t, w x * R x) + v ^ 2 * (q m - q s) ^ 2 / 2 <
      ∫ x in m..t, dw x * J x := by
  let Q : ℝ → ℝ := fun x => q x - q s
  have hQ : ContinuousOn Q (Icc m s) := hq.sub continuousOn_const
  have hiQ : IntervalIntegrable Q volume m s := hQ.intervalIntegrable_of_Icc hms.le
  let f : ℝ → ℝ := fun x => v * q s * R x + v ^ 2 * Q x
  have hf : IntervalIntegrable f volume m s :=
    (hR.const_mul (v * q s)).add (hiQ.const_mul (v ^ 2))
  have hfc : ContinuousOn f (Ioo m s) :=
    (continuousOn_const.mul hRc).add (continuousOn_const.mul (hQ.mono Ioo_subset_Icc_self))
  have hb : ∀ x ∈ Ioo m s, (∫ y in x..s, f y) < J x := by
    intro x hx
    have hsub : uIcc x s ⊆ uIcc m s := by
      rw [uIcc_of_le hx.2.le, uIcc_of_le hms.le]
      exact Icc_subset_Icc hx.1.le le_rfl
    dsimp only [f]
    rw [intervalIntegral.integral_add ((hR.mono_set hsub).const_mul (v * q s))
        ((hiQ.mono_set hsub).const_mul (v ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact hbridge x hx
  have ht := hms.le.trans hst
  have hleft : IntervalIntegrable (fun x => dw x * J x) volume m s := by
    apply hJ.mono_set
    rw [uIcc_of_le hms.le, uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hst
  have hright : IntervalIntegrable (fun x => dw x * J x) volume s t := by
    apply hJ.mono_set
    rw [uIcc_of_le hst, uIcc_of_le ht]
    exact Icc_subset_Icc hms.le le_rfl
  have hnonneg : 0 ≤ ∫ x in s..t, dw x * J x := by
    have hzero : IntervalIntegrable (fun _ => (0 : ℝ)) volume s t := intervalIntegrable_const
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on_of_le_Ioo hst hzero hright htail
  have hstrict := weighted_strict hms hw hdw hw' hm hdwpos hf hfc hleft hb
  have hwr : IntervalIntegrable (fun x => w x * R x) volume m s :=
    hR.continuousOn_mul (by rw [uIcc_of_le hms.le]; exact hw)
  have hwq : IntervalIntegrable (fun x => w x * Q x) volume m s :=
    (hw.mul hQ).intervalIntegrable_of_Icc hms.le
  have heq : (fun x => w x * f x) =
      (fun x => v * q s * (w x * R x) + v ^ 2 * (w x * Q x)) := by
    funext x
    dsimp only [f]
    ring
  rw [heq, intervalIntegral.integral_add (hwr.const_mul (v * q s)) (hwq.const_mul (v ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hstrict
  have hsq : (∫ x in m..s, w x * Q x) = (q m - q s) ^ 2 / 2 :=
    square_integral hms.le hw hq hq'
  have hcut' : v * q s * (∫ x in m..t, w x * R x) =
      v * q s * (∫ x in m..s, w x * R x) := by
    rcases hcut with h | h
    · rw [h]
    · rw [h, mul_zero, zero_mul, zero_mul]
  rw [hcut', ← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  rw [hsq] at hstrict
  linarith only [hstrict, hnonneg]


end Septic.High


end

@[expose] public section

/-!
# Moving endpoint correction in (16)

The first coordinate of the two-variable functions is the ordinate y.
The second is the peak parameter t. The proof first separates their
derivatives, then evaluates the Schwarzian on the two sections at height d.
The integral of the fixed-ordinate Schwarzian is a separate step.
-/

open Filter
open scoped Topology

namespace Septic.Endpoint

noncomputable section

variable {t w c : ℝ} {y X : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
  {D : (ℝ × ℝ) →L[ℝ] ℝ}

/-- Derivative in t with the ordinate held fixed. -/
def partialT (n : ℝ × ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (fun s => n (z, s)) t

/-- Split the tangent vector (w,1) into the two coordinate directions.
The ordinate derivative is a genuine one-variable derivative. -/
theorem moving_derivative (hn : HasFDerivAt n D (y t, t))
    (hy : HasDerivAt y w t) (hc : HasDerivAt (fun r => n (r, t)) c (y t)) :
    HasDerivAt (fun s => n (y s, s)) (partialT n (y t) t + c * w) t := by
  have h₁ : HasDerivAt (fun r => n (r, t)) (D (1, 0)) (y t) :=
    hn.comp_hasDerivAt_of_eq (y t)
      ((hasDerivAt_id' (y t)).prodMk (hasDerivAt_const (y t) t)) rfl
  have h₂ : HasDerivAt (fun s => n (y t, s)) (D (0, 1)) t :=
    hn.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (y t)).prodMk (hasDerivAt_id' t)) rfl
  have h₃ : HasDerivAt (fun s => n (y s, s)) (D (w, 1)) t :=
    hn.comp_hasDerivAt_of_eq t (hy.prodMk (hasDerivAt_id' t)) rfl
  have split : (w, (1 : ℝ)) = (0, 1) + w • ((1, 0) : ℝ × ℝ) := by
    ext <;> simp
  have hsum : D (w, 1) = partialT n (y t) t + c * w := by
    unfold partialT
    rw [split, map_add, map_smul, smul_eq_mul, h₁.unique hc, h₂.deriv, mul_comm w c]
  rw [← hsum]
  exact h₃

def slope (X : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv X) t / deriv X t

def schwarz (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (slope X) t - (slope X t)^2 / 2

def fixedSchwarz (n : ℝ × ℝ → ℝ) (z t : ℝ) : ℝ :=
  partialT n z t - n (z, t)^2 / 2

/-- In the application ξ = u_t and this is n = u_tt / ξ. -/
def fieldSlope (ξ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT ξ p.1 p.2 / ξ p

/-- At k(d) = 0 the term from the motion of the section in ξ vanishes
for every nearby peak. This yields the local identity needed before
differentiating the endpoint slope. -/
theorem slope_at_turn {ξ : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {d : ℝ}
    (hk : k d = 0) (hX : deriv X =ᶠ[𝓝 t] fun s => ξ (y s, s))
    (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ y s)
    (hξ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ξ (y s, s))
    (hc : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => ξ (r, s)) (k d * ξ (y s, s)) (y s)) :
    slope X =ᶠ[𝓝 t] fun s => fieldSlope ξ (y s, s) := by
  filter_upwards [hX, hX.deriv, hy, hξ, hc] with s h₁ h₂ h₃ h₄ h₅
  have hm := moving_derivative h₄.hasFDerivAt h₃.hasDerivAt h₅
  simp only [hk, zero_mul, add_zero] at hm
  change deriv (deriv X) s / deriv X s = partialT ξ (y s) s / ξ (y s, s)
  rw [h₂, hm.deriv, h₁]

/-- The signed correction when the ordinate velocity is w. -/
theorem moving_schwarz (hn : HasFDerivAt n D (y t, t)) (hy : HasDerivAt y w t)
    (hc : HasDerivAt (fun r => n (r, t)) c (y t))
    (hX : slope X =ᶠ[𝓝 t] fun s => n (y s, s)) :
    schwarz X t = fixedSchwarz n (y t) t + c * w := by
  have hb := (moving_derivative hn hy hc).congr_of_eventuallyEq hX
  have hval : slope X t = n (y t, t) := hX.self_of_nhds
  unfold schwarz fixedSchwarz
  rw [hb.deriv, hval]
  ring

/-- At a fixed section, ξ = AU or BV, while the endpoint velocity is
respectively U or -V. The map D is the Fréchet derivative of n. -/
structure SectionData (n : ℝ × ℝ → ℝ) (X y : ℝ → ℝ)
    (t κ ξ w : ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ) : Prop where
  diff : HasFDerivAt n D (y t, t)
  speed : HasDerivAt y w t
  ordinate : HasDerivAt (fun r => n (r, t)) (κ * ξ) (y t)
  matchSlope : slope X =ᶠ[𝓝 t] fun s => n (y s, s)

variable {Y z : ℝ → ℝ} {E : (ℝ × ℝ) →L[ℝ] ℝ} {κ A B U V : ℝ}

theorem upper_correction (hp : SectionData n X y t κ (A * U) U D) :
    schwarz X t = fixedSchwarz n (y t) t + κ * A * U^2 := by
  rw [moving_schwarz hp.diff hp.speed hp.ordinate hp.matchSlope]
  ring

theorem lower_correction (hm : SectionData n Y z t κ (B * V) (-V) E) :
    schwarz Y t = fixedSchwarz n (z t) t - κ * B * V^2 := by
  rw [moving_schwarz hm.diff hm.speed hm.ordinate hm.matchSlope]
  ring

/-- The local part of equation (16), with κ = k'(d). The remaining
difference of fixed-ordinate Schwarzians is the term to integrate in y. -/
theorem correction_difference (hp : SectionData n X y t κ (A * U) U D)
    (hm : SectionData n Y z t κ (B * V) (-V) E) :
    schwarz X t - schwarz Y t =
      κ * (A * U^2 + B * V^2) + (fixedSchwarz n (y t) t - fixedSchwarz n (z t) t) := by
  rw [upper_correction hp, lower_correction hm]
  ring

end

end Septic.Endpoint

end


@[expose] public section
namespace Septic
open Set MeasureTheory

/-- Analytic hypotheses still to be supplied by the half-orbit problem.
The functions here belong to one peak t. There is no continuity assumption
at the peak for U, V or J on the upper interval.
dq represents q'; w and dw represent k' and k''. -/
structure ArcData (d m t z l : ℝ) where
  s : ℝ
  dm : d < m
  ms : m < s
  st : s ≤ t
  q : ℝ → ℝ
  dq : ℝ → ℝ
  V : ℝ → ℝ
  dV : ℝ → ℝ
  U : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  J : ℝ → ℝ
  dJ : ℝ → ℝ
  w : ℝ → ℝ
  dw : ℝ → ℝ
  H₂ : ℝ
  Zd : ℝ
  hPair : 0 < H₂
  hTransport : z = Zd + 3 * H₂
  hZ : Zd = -(dq d * J d) + ∫ x in d..t, dw x * J x
  hSplit : 0 < (∫ x in m..t, w x * (U x + V x)) - (∫ x in d..m, dq x * V x) - l
  qC : ContinuousOn q (Icc d s)
  dqC : ContinuousOn dq (Icc d m)
  dwC : ContinuousOn dw (Icc d s)
  wC : ContinuousOn w (Icc m s)
  VC : ContinuousOn V (Icc d m)
  JC : ContinuousOn J (Icc d m)
  dJC : ContinuousOn dJ (Icc d m)
  dqm : dq m = 0
  wm : w m = 0
  qD : ∀ x ∈ Ioo d m, HasDerivAt q (dq x) x
  qD2 : ∀ x ∈ Ioo d m, HasDerivAt dq (-dw x) x
  vD : ∀ x ∈ Ioo d m, HasDerivAt V (dV x) x
  jD : ∀ x ∈ Ioo d m, HasDerivAt J (dJ x) x
  wD : ∀ x ∈ Ioo m s, HasDerivAt w (dw x) x
  qRight : ∀ x ∈ Ioo m s, HasDerivAt q (-w x) x
  q0 : ∀ x ∈ Icc d m, 0 ≤ q x
  dq0 : ∀ x ∈ Icc d m, 0 ≤ dq x
  dqPos : ∀ x ∈ Ioo d m, 0 < dq x
  dV0 : ∀ x ∈ Ioo d m, 0 ≤ dV x
  Vpos : ∀ x ∈ Icc d m, 0 < V x
  Apos : ∀ x ∈ Ico d s, 0 < A x
  Bpos : ∀ x ∈ Ico d s, 0 < B x
  Upos : ∀ x ∈ Ioo m s, 0 < U x
  dwpos : ∀ x ∈ Ioo m s, 0 < dw x
  djEq : ∀ x ∈ Icc d m, dJ x = (1/A x + q x)*U x^2 + (1/B x - q x)*V x^2
  jEq : ∀ x ∈ Ioo m s, J x = A x * U x ^ 2 + B x * V x ^ 2
  cut : s = t ∨ q s = 0
  delta : 0 ≤ q s
  qmin : ∀ x ∈ Ioo m s, q s ≤ q x
  vmin : ∀ x ∈ Ioo m s, V m ≤ V x
  tail : ∀ x ∈ Ioo s t, 0 ≤ dw x * J x
  Ui : IntervalIntegrable U volume m s
  Vi : IntervalIntegrable V volume m s
  RC : ContinuousOn (fun x => U x + V x) (Ioo m s)
  Ki : IntervalIntegrable (fun x => w x * (U x + V x)) volume m t
  Ji : IntervalIntegrable (fun x => dw x * J x) volume m t
  -- The next two fields encode the product identities, including peak limits.
  endBV : ℝ
  endU : ∀ x ∈ Ioo m s, q s * (∫ y in x..s, U y) < endBV
  prodB : ∀ x ∈ Ioo m s, B x * V x = endBV + ∫ y in x..s, q y * V y

noncomputable def ArcData.toInputs {d m t z l : ℝ} (E : ArcData d m t z l) :
    Inputs z l := by
  have hsub : Icc d m ⊆ Icc d E.s := Icc_subset_Icc le_rfl E.ms.le
  have hr : Icc m E.s ⊆ Icc d E.s := Icc_subset_Icc E.dm.le le_rfl
  have hv := E.Vpos m ⟨E.dm.le, le_rfl⟩
  refine ⟨E.q m, E.V m, E.q E.s, (∫ x in d..m, E.dq x * E.V x),
      (∫ x in m..t, E.w x * (E.U x + E.V x)), (∫ x in m..t, E.dw x * E.J x),
      E.Zd, E.H₂, mul_nonneg hv.le E.delta, E.hPair, E.hTransport, E.hSplit, ?_, ?_⟩
  · have hs := Cost.split_cost E.dm.le E.dqC E.JC (E.dwC.mono hsub) E.dJC E.qD2
        E.jD E.dqm E.Ji E.hZ
    refine Cost.cost_strict E.dm (E.qC.mono hsub) E.dqC E.VC E.dJC E.qD E.vD
        (fun x hx => E.q0 x (Ioo_subset_Icc_self hx)) E.dV0 E.dq0 E.dqPos
        (fun x hx => (E.Vpos x hx).le) ?_ hs
    intro x hx
    have hxs : x ∈ Ico d E.s := ⟨hx.1, hx.2.trans_lt E.ms⟩
    exact Cost.J_lower (E.Apos x hxs) (E.Bpos x hxs) (E.Vpos x hx) (E.q0 x hx) (E.djEq x hx)
  · refine High.high_bound (R := fun x => E.U x + E.V x) (E.V m) E.ms E.st E.wC
        (E.dwC.mono hr) E.wD E.wm E.dwpos (E.qC.mono hr) E.qRight (E.Ui.add E.Vi)
        E.RC E.Ji E.tail E.cut ?_
    intro x hx
    have hxs : x ∈ Ico d E.s := ⟨(E.dm.trans hx.1).le, hx.2⟩
    have sub : uIcc x E.s ⊆ uIcc m E.s := by
      rw [uIcc_of_le hx.2.le, uIcc_of_le E.ms.le]
      exact Icc_subset_Icc hx.1.le le_rfl
    have hir := High.bridge_rest hx.2.le
        (E.qC.mono (Icc_subset_Icc hxs.1 le_rfl)) (E.Vi.mono_set sub)
        (fun y hy => E.qmin y ⟨hx.1.trans hy.1, hy.2⟩)
        (fun y hy => E.vmin y ⟨hx.1.trans hy.1, hy.2⟩)
    rw [E.jEq x hx, intervalIntegral.integral_add (E.Ui.mono_set sub) (E.Vi.mono_set sub)]
    exact Bridge.bridge (E.Apos x hxs) (E.Bpos x hxs) (E.Upos x hx) hv (E.vmin x hx)
      (E.endU x hx) (E.prodB x hx) hir

/-- The main conditional result, with integral comparison and counting
in one proof. It does not instantiate the assumptions for the ODE. -/
theorem bound_from_arc_data {J : Set ℝ} {P Q D : ℝ → ℝ} {d m a b c f : ℝ}
    (hj : J.OrdConnected) (ho : IsOpen J) (hd : ContinuousOn D J)
    (hp : ∀ t ∈ J, Flow.Regular P t) (hq : ∀ t ∈ J, Flow.Regular Q t)
    (key : ∀ t ∈ J, deriv D t = P t - Q t)
    (cutoff : ∀ t ∈ J, Flow.ratioLog P Q t = 0 → d < t)
    (early : ∀ t ∈ J, d < t → t ≤ m → deriv (Flow.ratioLog P Q) t < 0)
    (arc : ∀ t ∈ J, m < t → ArcData d m t (Flow.Z P Q t) (deriv (Flow.ratioLog P Q) t))
    (roots : Count.Four D J a b c f) : False :=
  conditional_bound hj ho hd hp hq key cutoff early
    (fun t ht h => (arc t ht h).toInputs) roots

end Septic

end
