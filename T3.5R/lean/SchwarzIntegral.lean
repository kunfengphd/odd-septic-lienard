module

public import Shape
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Weighted Schwarzian estimate, Appendix D4.
The right-hand estimate uses a differential comparison against a compensator.
In particular the integrands can be unbounded at the peak. -/
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace T35.SchwarzIntegral

/-- The endpoint values of the derivative can be singular. -/
theorem compare {a b : ℝ} {g φ : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (hi : IntervalIntegrable φ volume a b)
    (h : ∀ x ∈ Ioo a b, ∃ w, HasDerivAt g w x ∧ w ≤ φ x) :
    g b - g a ≤ ∫ x in a..b, φ x := by
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv g) hab hc
  · intro x hx
    obtain ⟨w, hw, _⟩ := h x hx
    rw [hw.deriv]
    exact hw.hasDerivWithinAt
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi
  · intro x hx
    obtain ⟨w, hw, hle⟩ := h x hx
    rw [hw.deriv]
    exact hle

/-- Lower segment. The three functions in the integrand are the derivative
of k', the density J, and the nonnegative density i = q' V. -/
theorem lower {d m : ℝ} {l l' J i F : ℝ → ℝ}
    (hdm : d ≤ m) (hlm : l m = 0)
    (hc : ContinuousOn (fun x => l x * J x) (Icc d m))
    (hl : ∀ x ∈ Ioo d m, HasDerivAt l (l' x) x)
    (hi : ContinuousOn i (Icc d m))
    (hF : ContinuousOn F (Icc d m))
    (hdF : ∀ x ∈ Ioo d m, ∃ w, HasDerivAt F w x ∧ i x ≤ w)
    (hn : ∀ x ∈ Ioo d m, 0 ≤ i x)
    (hdJ : ∀ x ∈ Ioo d m, ∃ w, HasDerivAt J w x ∧ l x * w ≤ i x * F x)
    (ht : IntervalIntegrable (fun x => l' x * J x) volume d m) :
    let I := ∫ x in d..m, i x;
    -F m * I + I^2 / 2 ≤ l d * J d + ∫ x in d..m, l' x * J x := by
  let r (x : ℝ) := ∫ y in x..m, i y
  have hr : ContinuousOn r (Icc d m) := by
    have ii : IntegrableOn i (uIcc d m) := by
      rw [uIcc_of_le hdm]
      exact hi.integrableOn_Icc
    have H := intervalIntegral.continuousOn_primitive_interval_left ii
    rw [uIcc_of_le hdm] at H
    exact H
  have hdr (x : ℝ) (hx : x ∈ Ioo d m) : HasDerivAt r (-i x) x := by
    have ho : ContinuousOn i (Ioo d m) := hi.mono Ioo_subset_Icc_self
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.2.le]
      exact hi.mono (Icc_subset_Icc hx.1.le le_rfl)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ho x hx
    · exact ho.continuousAt (isOpen_Ioo.mem_nhds hx)
  have he : r m = 0 := by simp [r]
  have hrF (x : ℝ) (hx : x ∈ Ioo d m) : F x + r x ≤ F m := by
    have mo : MonotoneOn (fun y => F y + r y) (Icc d m) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc d m) (hF.add hr)
      · rw [interior_Icc]
        intro y hy
        obtain ⟨w, hw, _⟩ := hdF y hy
        exact (hw.add (hdr y hy)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        obtain ⟨w, hw, hle⟩ := hdF y hy
        have hdy : HasDerivAt (F + r) (w + -i y) y := hw.add (hdr y hy)
        rw [hdy.deriv]
        linarith
    simpa only [he, add_zero] using mo (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hdm) hx.2.le
  let S (x : ℝ) := l x * J x + F m * r x - r x ^ 2 / 2
  have hs : ContinuousOn S (Icc d m) :=
    (hc.add (continuousOn_const.mul hr)).sub ((hr.pow 2).div_const 2)
  have hh : S m - S d ≤ ∫ x in d..m, l' x * J x := by
    apply compare hdm hs ht
    intro x hx
    obtain ⟨w, hw, hle⟩ := hdJ x hx
    refine ⟨_, (((hl x hx).mul hw).add ((hdr x hx).const_mul (F m))).sub
      (((hdr x hx).pow 2).div_const 2), ?_⟩
    dsimp
    linarith only [hle, mul_le_mul_of_nonneg_left (hrF x hx) (hn x hx)]
  change -F m * r d + r d ^ 2 / 2 ≤ _
  dsimp only [S] at hh
  rw [hlm, he] at hh
  linarith only [hh]

/-- The elementary right-segment inequality. Here a=A U and b=B V,
including their continuous limiting values at the peak. The switch ι
is 1 on a segment reaching the peak, and 0 otherwise. -/
theorem upper_point {v δ ι q l r A B U V : ℝ}
    (hv : 0 ≤ v) (hι : 0 ≤ ι) (he : ι * δ = δ)
    (hq : δ ≤ q) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : v ≤ V) :
    r * (v * (B - ι*A)) + l * (v * (-q*V - ι*(q*U))) -
      v^2 * (2*(q-δ)*(-l)) / 2 ≤ r * (A*U+B*V) - v*δ*(l*(U+V)) := by
  have h0 : 0 ≤ q - δ := sub_nonneg.mpr hq
  have h1 : 0 ≤ A*U+B*V-v*(B-ι*A) := by
    linarith only [mul_nonneg hA hU, mul_le_mul_of_nonneg_left hV hB,
      mul_nonneg hv (mul_nonneg hι hA)]
  have h2 : 0 ≤ v*(q*V + ι*(q*U)) - v*δ*(U+V)-v^2*(q-δ) := by
    have h3 : 0 ≤ ι*q - δ := by linarith only [he, mul_nonneg hι h0]
    linarith only [mul_nonneg hv (mul_nonneg h0 (sub_nonneg.mpr hV)),
      mul_nonneg hv (mul_nonneg h3 hU)]
  linarith only [mul_nonneg hr h1, mul_nonneg hl h2]

/-- Integrate without changing the order of two improper integrals.
At s=t take ι=1 and B(s)=A(s)=1. If s<t take ι=δ=0. -/
theorem upper {m s v δ ι : ℝ} {l l' q A B U V : ℝ → ℝ}
    (hms : m ≤ s) (hlm : l m = 0) (hqs : q s = δ)
    (hv : 0 ≤ v) (hι : 0 ≤ ι) (he : ι * δ = δ)
    (hls : 0 ≤ l s) (hend : 0 ≤ B s - ι*A s)
    (hcl : ContinuousOn l (Icc m s)) (hcq : ContinuousOn q (Icc m s))
    (hca : ContinuousOn A (Icc m s)) (hcb : ContinuousOn B (Icc m s))
    (hl : ∀ x ∈ Ioo m s, HasDerivAt l (l' x) x)
    (hdq : ∀ x ∈ Ioo m s, HasDerivAt q (-l x) x)
    (hda : ∀ x ∈ Ioo m s, HasDerivAt A (q x * U x) x)
    (hdb : ∀ x ∈ Ioo m s, HasDerivAt B (-q x * V x) x)
    (hn : ∀ x ∈ Ioo m s, δ ≤ q x ∧ 0 ≤ l x ∧ 0 ≤ l' x ∧
      0 ≤ A x ∧ 0 ≤ B x ∧ 0 ≤ U x ∧ v ≤ V x)
    (ht : IntervalIntegrable (fun x => l' x * (A x * U x + B x * V x)) volume m s)
    (hk : IntervalIntegrable (fun x => l x * (U x + V x)) volume m s) :
    v * δ * (∫ x in m..s, l x * (U x + V x)) + v^2 * (q m - δ)^2 / 2 ≤
      ∫ x in m..s, l' x * (A x * U x + B x * V x) := by
  let S (x : ℝ) := l x * (v * (B x - ι * A x)) - v^2 * (q x - δ)^2 / 2
  have hs : ContinuousOn S (Icc m s) :=
    (hcl.mul (continuousOn_const.mul (hcb.sub (continuousOn_const.mul hca)))).sub
      ((continuousOn_const.mul ((hcq.sub continuousOn_const).pow 2)).div_const 2)
  have h : S s - S m ≤ ∫ x in m..s,
      l' x * (A x * U x + B x * V x) - v * δ * (l x * (U x + V x)) := by
    apply compare hms hs (ht.sub (hk.const_mul _))
    intro x hx
    obtain ⟨hq, h₁, h₂, hA, hB, hU, hV⟩ := hn x hx
    refine ⟨_, ((hl x hx).mul (((hdb x hx).sub ((hda x hx).const_mul ι)).const_mul v)).sub
      (((((hdq x hx).sub_const δ).pow 2).const_mul (v^2)).div_const 2), ?_⟩
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply] using
      upper_point hv hι he hq h₁ h₂ hA hB hU hV
  rw [intervalIntegral.integral_sub ht (hk.const_mul (v*δ)),
    intervalIntegral.integral_const_mul] at h
  dsimp only [S] at h
  rw [hlm, hqs] at h
  linarith only [h, mul_nonneg hls (mul_nonneg hv hend)]

/-- The unused portion of 3H supplies both strict margins in Shape's
square completion. Thus neither improper integral needs strict comparison. -/
theorem finish {H T I K D Z v δ p L : ℝ}
    (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hH : 0 < H)
    (hD : D < K - I)
    (hZ : Z = 3 * H + L + T)
    (hL : -(p * v) * I + I^2 / 2 ≤ L)
    (hT : v * δ * K + v^2 * (p - δ)^2 / 2 ≤ T) :
    0 < Z - v * δ * D := by
  exact Shape.weighted_schwarzian (H := H / 3) (T := T + H) (p := p)
    hv hδ (by linarith only [hH]) hD (by linarith only [hH, hZ, hL])
    (by linarith only [hT, hH])

/-- Nonnegativity is only needed on the open interval. -/
theorem nonneg {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hn : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  have h := compare (g := fun _ => 0) hab continuousOn_const hi
    (fun x hx => ⟨0, hasDerivAt_const x 0, hn x hx⟩)
  simpa only [sub_self] using h

/-- Extend the right segment to t. Beyond s the coefficient δ vanishes. -/
theorem extend {m s t v δ p : ℝ} {τ κ : ℝ → ℝ}
    (hst : s ≤ t) (he : s = t ∨ δ = 0)
    (ht : IntervalIntegrable τ volume m s)
    (ht' : IntervalIntegrable τ volume s t)
    (hn : ∀ x ∈ Ioo s t, 0 ≤ τ x)
    (h : v * δ * (∫ x in m..s, κ x) + v^2 * (p - δ)^2 / 2 ≤
      ∫ x in m..s, τ x) :
    v * δ * (∫ x in m..t, κ x) + v^2 * (p - δ)^2 / 2 ≤
      ∫ x in m..t, τ x := by
  rcases he with rfl | rfl
  · exact h
  · rw [← intervalIntegral.integral_add_adjacent_intervals ht ht']
    simp only [mul_zero, zero_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (nonneg hst ht' hn))

/-- On the lower segment A and B stand for the products AU and BV.
Only nonnegativity of the two velocity derivatives is needed. -/
theorem lower_point {x : ℝ} {l q A B U V : ℝ → ℝ}
    (hl : l x ≤ 0) (hq : 0 ≤ q x)
    (hA : 0 ≤ A x) (hB : 0 ≤ B x)
    (hdq : HasDerivAt q (-l x) x)
    (hda : HasDerivAt A (q x * U x) x)
    (hdb : HasDerivAt B (-q x * V x) x)
    {u w : ℝ} (hdu : HasDerivAt U u x) (hdv : HasDerivAt V w x)
    (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (∃ z, HasDerivAt (fun y => q y * V y) z x ∧ -l x * V x ≤ z) ∧
    (∃ z, HasDerivAt (fun y => A y * U y + B y * V y) z x ∧
      l x * z ≤ -l x * V x * (q x * V x)) := by
  constructor
  · exact ⟨_, hdq.mul hdv, le_add_of_nonneg_right (mul_nonneg hq hw)⟩
  · refine ⟨_, (hda.mul hdu).add (hdb.mul hdv), ?_⟩
    have h := add_nonneg (mul_nonneg hq (sq_nonneg (U x)))
      (add_nonneg (mul_nonneg hA hu) (mul_nonneg hB hw))
    linarith only [mul_nonpos_of_nonpos_of_nonneg hl h]

/-- A branch at the peak. The first variation P is the product of the
distance and U below the peak, and has a continuous trace at t. The
oriented ordinate y is increasing and has derivative equal to the inverse
distance. No value for U at t is prescribed. -/
structure Branch (d t : ℝ) (P U : ℝ → ℝ) : Prop where
  trace : ContinuousOn P (Icc d t)
  nn : ∀ x ∈ Ico d t, 0 ≤ P x
  speed : ∀ x ∈ Ico d t, 0 ≤ U x
  rate : ∀ x ∈ Ico d t, ∃ u, HasDerivAt U u x ∧ 0 ≤ u
  ordinate : ∃ y w : ℝ → ℝ, ContinuousOn y (Icc d t) ∧
    ∀ x ∈ Ioo d t, HasDerivAt y (w x) x ∧ 0 ≤ w x ∧ U x = P x * w x

variable {d m s t : ℝ} {P Q U V q l l' : ℝ → ℝ}

theorem Branch.integrable (H : Branch d t P U) (hdt : d ≤ t) :
    IntervalIntegrable U volume d t ∧
    IntervalIntegrable (fun x => P x * U x) volume d t := by
  obtain ⟨y, w, cy, hw⟩ := H.ordinate
  have iw : IntervalIntegrable w volume d t := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := y)
    · rwa [uIcc_of_le hdt]
    · rw [min_eq_left hdt, max_eq_right hdt]
      exact fun x hx => (hw x hx).1
    · rw [min_eq_left hdt, max_eq_right hdt]
      exact fun x hx => (hw x hx).2.1
  have cp : ContinuousOn P (uIcc d t) := by rw [uIcc_of_le hdt]; exact H.trace
  have iu : IntervalIntegrable U volume d t := by
    apply (iw.continuousOn_mul cp).congr_uIoo
    rw [uIoo_of_le hdt]
    exact fun x hx => (hw x hx).2.2.symm
  exact ⟨iu, iu.continuousOn_mul cp⟩

theorem Branch.continuous (H : Branch d t P U) : ContinuousOn U (Ico d t) := by
  intro x hx
  obtain ⟨_, hu, _⟩ := H.rate x hx
  exact hu.continuousAt.continuousWithinAt

theorem Branch.monotone (H : Branch d t P U) : MonotoneOn U (Ico d t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) H.continuous
  · intro x hx
    obtain ⟨_, hu, _⟩ := H.rate x (interior_subset hx)
    exact hu.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_, hu, hn⟩ := H.rate x (interior_subset hx)
    rwa [hu.deriv]

theorem restrict {f : ℝ → ℝ} (hi : IntervalIntegrable f volume d t)
    (hdm : d ≤ m) (hms : m ≤ s) (hst : s ≤ t) : IntervalIntegrable f volume m s := by
  apply hi.mono_set
  rw [uIcc_of_le hms, uIcc_of_le (hdm.trans (hms.trans hst))]
  exact Icc_subset_Icc hdm hst

/-- Scalar sign and derivative data. Here q = -k, l = k' and l' = k''.
The larger root e may lie on either side of the peak. -/
structure Cut (d m s t : ℝ) (q l l' : ℝ → ℝ) : Prop where
  dm : d < m
  ms : m < s
  st : s ≤ t
  stop : s = t ∨ q s = 0
  start : q d = 0
  delta : 0 ≤ q s
  turn : l m = 0
  cq : ContinuousOn q (Icc d s)
  cl : ContinuousOn l (Icc d t)
  cl' : ContinuousOn l' (Icc d t)
  dq : ∀ x ∈ Ioo d s, HasDerivAt q (-l x) x
  dl : ∀ x ∈ Ioo d t, HasDerivAt l (l' x) x
  left : ∀ x ∈ Ioo d m, l x ≤ 0
  right : ∀ x ∈ Ioc m t, 0 ≤ l x
  convex : ∀ x ∈ Ioo m t, 0 ≤ l' x

theorem Cut.left_q (C : Cut d m s t q l l') (x : ℝ) (hx : x ∈ Ioo d m) : 0 ≤ q x := by
  have mo : MonotoneOn q (Icc d m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (C.cq.mono (Icc_subset_Icc le_rfl C.ms.le))
    · rw [interior_Icc]
      exact fun y hy => (C.dq y ⟨hy.1, hy.2.trans C.ms⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(C.dq y ⟨hy.1, hy.2.trans C.ms⟩).deriv]
      exact neg_nonneg.mpr (C.left y hy)
  rw [← C.start]
  exact mo (left_mem_Icc.mpr C.dm.le) (Ioo_subset_Icc_self hx) hx.1.le

theorem Cut.right_q (C : Cut d m s t q l l') (x : ℝ) (hx : x ∈ Ioo m s) : q s ≤ q x := by
  have mo : AntitoneOn q (Icc m s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (C.cq.mono (Icc_subset_Icc C.dm.le le_rfl))
    · rw [interior_Icc]
      exact fun y hy => (C.dq y ⟨C.dm.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(C.dq y ⟨C.dm.trans hy.1, hy.2⟩).deriv]
      exact neg_nonpos.mpr (C.right y ⟨hy.1, hy.2.le.trans C.st⟩)
  exact mo (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr C.ms.le) hx.2.le

/-- Both continuous traces have the same value at the peak. -/
structure Pair (d t : ℝ) (q P Q U V : ℝ → ℝ) : Prop where
  a : Branch d t P U
  b : Branch d t Q V
  meet : P t = Q t
  da : ∀ x ∈ Ioo d t, HasDerivAt P (q x * U x) x
  db : ∀ x ∈ Ioo d t, HasDerivAt Q (-q x * V x) x

def density (P Q U V : ℝ → ℝ) (x : ℝ) := P x * U x + Q x * V x

theorem Pair.integrable (B : Pair d t q P Q U V) (C : Cut d m s t q l l') :
    IntervalIntegrable (fun x => l x * (U x + V x)) volume d t ∧
    IntervalIntegrable (fun x => l' x * density P Q U V x) volume d t := by
  have hdt := (C.dm.trans C.ms).le.trans C.st
  obtain ⟨iu, ip⟩ := B.a.integrable hdt
  obtain ⟨iv, iq⟩ := B.b.integrable hdt
  exact ⟨(iu.add iv).continuousOn_mul (g := l) (by rw [uIcc_of_le hdt]; exact C.cl),
    (ip.add iq).continuousOn_mul (g := l') (by rw [uIcc_of_le hdt]; exact C.cl')⟩

theorem Pair.left (B : Pair d t q P Q U V) (C : Cut d m s t q l l') :
    let I := ∫ x in d..m, -l x * V x;
    -(q m * V m) * I + I^2 / 2 ≤
      l d * density P Q U V d + ∫ x in d..m, l' x * density P Q U V x := by
  have mt := C.ms.trans_le C.st
  have sub : Icc d m ⊆ Icc d t := Icc_subset_Icc le_rfl mt.le
  have sub' : Icc d m ⊆ Ico d t := fun _ hx => ⟨hx.1, hx.2.trans_lt mt⟩
  have cl := C.cl.mono sub
  have cu := B.a.continuous.mono sub'
  have cv := B.b.continuous.mono sub'
  have cp := B.a.trace.mono sub
  have cq := B.b.trace.mono sub
  have pt (x : ℝ) (hx : x ∈ Ioo d m) :
      (∃ z, HasDerivAt (fun y => q y * V y) z x ∧ -l x * V x ≤ z) ∧
      (∃ z, HasDerivAt (density P Q U V) z x ∧ l x * z ≤ -l x * V x * (q x * V x)) := by
    have hx' : x ∈ Ioo d t := ⟨hx.1, hx.2.trans mt⟩
    have hx'' := sub' (Ioo_subset_Icc_self hx)
    obtain ⟨_, du, hu⟩ := B.a.rate x hx''
    obtain ⟨_, dv, hv⟩ := B.b.rate x hx''
    exact lower_point (C.left x hx) (C.left_q x hx) (B.a.nn x hx'') (B.b.nn x hx'')
      (C.dq x ⟨hx.1, hx.2.trans C.ms⟩) (B.da x hx') (B.db x hx') du dv hu hv
  exact lower (l := l) (l' := l') (J := density P Q U V) (i := fun x => -l x * V x)
    (F := fun x => q x * V x) C.dm.le C.turn (cl.mul ((cp.mul cu).add (cq.mul cv)))
    (fun x hx => C.dl x ⟨hx.1, hx.2.trans mt⟩) (cl.neg.mul cv)
    ((C.cq.mono (Icc_subset_Icc le_rfl C.ms.le)).mul cv)
    (fun x hx => (pt x hx).1)
    (fun x hx => mul_nonneg (neg_nonneg.mpr (C.left x hx))
      (B.b.speed x (sub' (Ioo_subset_Icc_self hx))))
    (fun x hx => (pt x hx).2) (restrict (B.integrable C).2 le_rfl C.dm.le mt.le)

theorem Pair.right (B : Pair d t q P Q U V) (C : Cut d m s t q l l') :
    V m * q s * (∫ x in m..t, l x * (U x + V x)) + (V m)^2 * (q m - q s)^2 / 2 ≤
      ∫ x in m..t, l' x * density P Q U V x := by
  obtain ⟨ik, ij⟩ := B.integrable C
  have mt := C.ms.trans_le C.st
  have it := restrict ij C.dm.le C.ms.le C.st
  have sub : Icc m s ⊆ Icc d t := Icc_subset_Icc C.dm.le C.st
  have int (x : ℝ) (hx : x ∈ Ioo m s) : x ∈ Ioo d t :=
    ⟨C.dm.trans hx.1, hx.2.trans_le C.st⟩
  have hm : m ∈ Ico d t := ⟨C.dm.le, mt⟩
  refine extend C.st C.stop it (restrict ij (C.dm.trans C.ms).le C.st le_rfl) ?_ ?_
  · intro x hx
    have h : x ∈ Ico d t := ⟨(C.dm.trans (C.ms.trans hx.1)).le, hx.2⟩
    exact mul_nonneg (C.convex x ⟨C.ms.trans hx.1, hx.2⟩)
      (add_nonneg (mul_nonneg (B.a.nn x h) (B.a.speed x h))
        (mul_nonneg (B.b.nn x h) (B.b.speed x h)))
  have sw : ∃ ι : ℝ, 0 ≤ ι ∧ ι * q s = q s ∧ 0 ≤ Q s - ι * P s := by
    rcases C.st.eq_or_lt with he | ht
    · exact ⟨1, zero_le_one, one_mul _, by rw [he, one_mul, B.meet, sub_self]⟩
    · refine ⟨0, le_rfl, by rw [C.stop.resolve_left ht.ne, zero_mul], ?_⟩
      rw [zero_mul, sub_zero]
      exact B.b.nn s ⟨(C.dm.trans C.ms).le, ht⟩
  obtain ⟨ι, hι, he, hend⟩ := sw
  refine upper (l := l) (l' := l') (q := q) (A := P) (B := Q) (U := U) (V := V)
    C.ms.le C.turn rfl (B.b.speed m hm) hι he (C.right s ⟨C.ms, C.st⟩) hend
    (C.cl.mono sub) (C.cq.mono (Icc_subset_Icc C.dm.le le_rfl))
    (B.a.trace.mono sub) (B.b.trace.mono sub)
    (fun x hx => C.dl x (int x hx)) (fun x hx => C.dq x ⟨C.dm.trans hx.1, hx.2⟩)
    (fun x hx => B.da x (int x hx)) (fun x hx => B.db x (int x hx)) ?_
    it (restrict ik C.dm.le C.ms.le C.st)
  intro x hx
  have h : x ∈ Ico d t := ⟨(int x hx).1.le, (int x hx).2⟩
  exact ⟨C.right_q x hx, C.right x ⟨hx.1, h.2.le⟩, C.convex x ⟨hx.1, h.2⟩,
    B.a.nn x h, B.b.nn x h, B.a.speed x h, B.b.monotone hm h hx.1.le⟩

/-- The slope estimate follows from the first transport formula and H₁ > 0. -/
theorem Pair.slope (B : Pair d t q P Q U V) (C : Cut d m s t q l l')
    {D H₁ : ℝ} (hp : 0 < H₁) (hd : D = (∫ x in d..t, l x * (U x + V x)) - H₁) :
    D < (∫ x in m..t, l x * (U x + V x)) - ∫ x in d..m, -l x * V x := by
  have mt := C.ms.trans_le C.st
  have dt := C.dm.trans mt
  have ik := (B.integrable C).1
  have iv := (B.b.integrable dt.le).1.continuousOn_mul (g := -l)
    (by rw [uIcc_of_le dt.le]; exact C.cl.neg)
  have il := restrict ik le_rfl C.dm.le mt.le
  have ir := restrict ik C.dm.le mt.le le_rfl
  have hle : (∫ x in d..m, l x * (U x + V x)) ≤ ∫ x in d..m, -(-l x * V x) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo C.dm.le il
      (restrict iv le_rfl C.dm.le mt.le).neg ?_
    intro x hx
    linarith only [mul_nonpos_of_nonpos_of_nonneg (C.left x hx)
      (B.a.speed x ⟨hx.1.le, hx.2.trans mt⟩)]
  rw [intervalIntegral.integral_neg] at hle
  rw [hd, ← intervalIntegral.integral_add_adjacent_intervals il ir]
  linarith only [hp, hle]

/-- D4 after the two transport identities. All endpoint integrability,
the split of the slope and both quadratic estimates follow from the
branch and cut data. Here D = (L₀)ₜ and Z is the Schwarzian difference. -/
theorem Pair.weighted (B : Pair d t q P Q U V) (C : Cut d m s t q l l')
    {D Z H₁ H₂ : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hd : D = (∫ x in d..t, l x * (U x + V x)) - H₁)
    (hz : Z = 3 * H₂ + l d * density P Q U V d + ∫ x in d..t, l' x * density P Q U V x) :
    0 < Z - V m * q s * D := by
  have mt := C.ms.trans_le C.st
  have ij := (B.integrable C).2
  refine finish (B.b.speed m ⟨C.dm.le, mt⟩) C.delta h₂ (B.slope C h₁ hd) ?_
    (B.left C) (B.right C)
  rw [hz, ← intervalIntegral.integral_add_adjacent_intervals
    (restrict ij le_rfl C.dm.le mt.le) (restrict ij C.dm.le mt.le le_rfl)]
  ring

/-- At a critical point the product term in the logarithmic identity
vanishes, so the second derivative of the logarithmic ratio is positive. -/
theorem Pair.stationary (B : Pair d t q P Q U V) (C : Cut d m s t q l l')
    {D E Z H₁ H₂ R : ℝ} (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hd : D = (∫ x in d..t, l x * (U x + V x)) - H₁)
    (hz : Z = 3 * H₂ + l d * density P Q U V d + ∫ x in d..t, l' x * density P Q U V x)
    (hlog : Z = E - D * R / 2) (hzero : D = 0) :
    0 < E := by
  have h := B.weighted C h₁ h₂ hd hz
  simpa only [hlog, hzero, zero_mul, mul_zero, zero_div, sub_zero] using h

end T35.SchwarzIntegral

#print axioms T35.SchwarzIntegral.Pair.weighted
#print axioms T35.SchwarzIntegral.Pair.stationary
