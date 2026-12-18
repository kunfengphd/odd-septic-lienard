module

public import T2
public import Inverse
public import Profile

@[expose] public section

/-!
# Transport across a regular turn

At fixed peak height t, the variable x denotes height and r denotes
ordinate. The two inverse branches y and z coalesce at t. Integrability
of the inverse speeds follows from the monotonicity of the ordinates,
with no prescribed blow-up rate at the peak. The two traces of a single
quantity at y and z have difference zero at the peak.
-/

namespace Septic.Transport

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d t m s l : ℝ} {A B U V y z ξ w dw q : ℝ → ℝ}

def J (A B U V : ℝ → ℝ) (x : ℝ) := A x * U x ^ 2 + B x * V x ^ 2

/-- The two branches have positive distances up to, but excluding,
the peak. The first variation itself is continuous there. -/
structure Upper (d t : ℝ) (A B U V y z ξ : ℝ → ℝ) : Prop where
  dt : d < t
  yc : ContinuousOn y (Icc d t)
  zc : ContinuousOn z (Icc d t)
  meet : y t = z t
  unit : ξ (y t) = 1
  py : ContinuousOn (ξ ∘ y) (Icc d t)
  pz : ContinuousOn (ξ ∘ z) (Icc d t)
  dy : ∀ x ∈ Ioo d t, HasDerivAt y (-1 / A x) x
  dz : ∀ x ∈ Ioo d t, HasDerivAt z (1 / B x) x
  ap : ∀ x ∈ Ico d t, 0 < A x
  bp : ∀ x ∈ Ico d t, 0 < B x
  up : ∀ x ∈ Ico d t, 0 < U x
  vp : ∀ x ∈ Ico d t, 0 < V x
  au : ∀ x ∈ Ico d t, ξ (y x) = A x * U x
  bv : ∀ x ∈ Ico d t, ξ (z x) = B x * V x

theorem speed_integrable (hdt : d < t) (hc : ContinuousOn y (Icc d t))
    (hd : ∀ x ∈ Ioo d t, HasDerivAt y (1 / A x) x)
    (hp : ∀ x ∈ Ico d t, 0 < A x) :
    IntervalIntegrable (fun x => 1 / A x) volume d t := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := y)
  · rwa [uIcc_of_le hdt.le]
  · simpa only [min_eq_left hdt.le, max_eq_right hdt.le] using hd
  · rw [min_eq_left hdt.le, max_eq_right hdt.le]
    exact fun x hx => (div_pos one_pos (hp x ⟨hx.1.le, hx.2⟩)).le

theorem component_integrable (hdt : d < t) {P : ℝ → ℝ} (hc : ContinuousOn P (Icc d t))
    (hp : ∀ x ∈ Ico d t, 0 < A x)
    (he : ∀ x ∈ Ico d t, P x = A x * U x)
    (hi : IntervalIntegrable (fun x => 1 / A x) volume d t) :
    IntervalIntegrable U volume d t ∧
      IntervalIntegrable (fun x => A x * U x ^ 2) volume d t := by
  have hi' : IntervalIntegrable U volume d t := by
    apply (hi.continuousOn_mul (g := P) (by rwa [uIcc_of_le hdt.le])).congr_uIoo
    rw [uIoo_of_le hdt.le]
    intro x hx
    have hv := hp x ⟨hx.1.le, hx.2⟩
    dsimp only
    rw [he x ⟨hx.1.le, hx.2⟩]
    field_simp
  refine ⟨hi', ?_⟩
  apply (hi'.continuousOn_mul (g := P) (by rwa [uIcc_of_le hdt.le])).congr_uIoo
  rw [uIoo_of_le hdt.le]
  intro x hx
  dsimp only
  rw [he x ⟨hx.1.le, hx.2⟩]
  ring

theorem Upper.integrable (H : Upper d t A B U V y z ξ) :
    IntervalIntegrable U volume d t ∧ IntervalIntegrable V volume d t ∧
      IntervalIntegrable (J A B U V) volume d t := by
  have y' : ∀ x ∈ Ioo d t, HasDerivAt (-y) (1 / A x) x := by
    intro x hx
    simpa only [neg_div, neg_neg] using (H.dy x hx).neg
  obtain ⟨hu,hu'⟩ := component_integrable H.dt H.py H.ap H.au
    (speed_integrable H.dt H.yc.neg y' H.ap)
  obtain ⟨hv,hv'⟩ := component_integrable H.dt H.pz H.bp H.bv
    (speed_integrable H.dt H.zc H.dz H.bp)
  exact ⟨hu,hv,hu'.add hv'⟩

theorem sub_integrable {f : ℝ → ℝ} (hi : IntervalIntegrable f volume d t)
    (h₁ : d ≤ m) (h₂ : m ≤ s) (h₃ : s ≤ t) : IntervalIntegrable f volume m s := by
  apply hi.mono_set
  rw [uIcc_of_le h₂, uIcc_of_le (h₁.trans (h₂.trans h₃))]
  exact Icc_subset_Icc h₁ h₃

/-- The fundamental theorem on a closed interval only needs derivatives
in the open interval. -/
theorem neg_ftc {f g : ℝ → ℝ} (ht : d ≤ t) (hc : ContinuousOn f (Icc d t))
    (hd : ∀ x ∈ Ioo d t, HasDerivAt f (-g x) x)
    (hi : IntervalIntegrable g volume d t) :
    f d = f t + ∫ x in d..t, g x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd hi.neg
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- Pulling the slope and Schwarzian transports back along both inverse
branches yields the two upper integrals with their actual endpoint. -/
theorem Upper.trace {n S : ℝ → ℝ} (H : Upper d t A B U V y z ξ)
    (hn : ContinuousOn (n ∘ y) (Icc d t)) (hn' : ContinuousOn (n ∘ z) (Icc d t))
    (hS : ContinuousOn (S ∘ y) (Icc d t)) (hS' : ContinuousOn (S ∘ z) (Icc d t))
    (hw : ContinuousOn w (Icc d t)) (hdw : ContinuousOn dw (Icc d t))
    (hy : ∀ x ∈ Ioo d t, HasDerivAt n (w x * ξ (y x)) (y x) ∧
      HasDerivAt S (dw x * ξ (y x)^2) (y x))
    (hz : ∀ x ∈ Ioo d t, HasDerivAt n (w x * ξ (z x)) (z x) ∧
      HasDerivAt S (dw x * ξ (z x)^2) (z x)) :
    n (y d) - n (z d) = (∫ x in d..t, w x * (U x + V x)) ∧
    S (y d) - S (z d) = (∫ x in d..t, dw x * J A B U V x) := by
  obtain ⟨hu,hv,hj⟩ := H.integrable
  have hK := (hu.add hv).continuousOn_mul (g := w) (by rwa [uIcc_of_le H.dt.le])
  have hT := hj.continuousOn_mul (g := dw) (by rwa [uIcc_of_le H.dt.le])
  have hslope (x : ℝ) (hx : x ∈ Ioo d t) :
      HasDerivAt (fun r => n (y r) - n (z r)) (-(w x * (U x + V x))) x := by
    have hi : x ∈ Ico d t := ⟨hx.1.le,hx.2⟩
    have ha := H.ap x hi
    have hb := H.bp x hi
    convert! (((hy x hx).1.comp x (H.dy x hx)).sub ((hz x hx).1.comp x (H.dz x hx))) using 1
    rw [H.au x hi, H.bv x hi]
    field_simp
    ring
  have hschwarz (x : ℝ) (hx : x ∈ Ioo d t) :
      HasDerivAt (fun r => S (y r) - S (z r)) (-(dw x * J A B U V x)) x := by
    have hi : x ∈ Ico d t := ⟨hx.1.le,hx.2⟩
    have ha := H.ap x hi
    have hb := H.bp x hi
    convert! (((hy x hx).2.comp x (H.dy x hx)).sub ((hz x hx).2.comp x (H.dz x hx))) using 1
    rw [H.au x hi, H.bv x hi]
    unfold J
    field_simp
    ring
  constructor
  · simpa only [Pi.sub_apply, Function.comp_apply, H.meet, sub_self, zero_add] using
      neg_ftc H.dt.le (hn.sub hn') hslope hK
  · simpa only [Pi.sub_apply, Function.comp_apply, H.meet, sub_self, zero_add] using
      neg_ftc H.dt.le (hS.sub hS') hschwarz hT


/-- Endpoint velocities P(x,t) and Q(x,t) and their first two peak
derivatives solve a common form of the variation equations in height. -/
def Jet (P : ℝ → ℝ → ℝ) (x t a b c : ℝ) : Prop :=
  Flow.Variation (fun h => P h t) (fun h => deriv (P h) t)
    (fun h => deriv (deriv (P h)) t) x a b c

variable {P Q F : ℝ → ℝ → ℝ} {x a b c : ℝ}

theorem Jet.trace (j : Jet P x t a b c)
    (hr : ∀ᶠ r in 𝓝 x, Flow.Regular (P r) t) :
    HasDerivAt (fun r => Flow.slope (P r) t) (b * P x t) x ∧
    HasDerivAt (fun r => Flow.schwarz (P r) t) (c * P x t ^ 2) x := by
  have hp := hr.self_of_nhds.pos.ne'
  refine ⟨Flow.slope_transport j hp, ?_⟩
  apply (Flow.schwarz_transport j hp).congr_of_eventuallyEq
  filter_upwards [hr] with r h
  exact Flow.schwarz_as_jet h

def C₁ (A B U V : ℝ → ℝ) (x : ℝ) := U x / A x ^ 2 + V x / B x ^ 2

def C₂ (A B U V : ℝ → ℝ) (x : ℝ) := U x ^ 2 / A x ^ 3 + V x ^ 2 / B x ^ 3

variable {k : ℝ → ℝ}

structure Lower (l d t : ℝ) (A B U V k : ℝ → ℝ) (P Q : ℝ → ℝ → ℝ) : Prop where
  ld : l < d
  rp : ∀ r ∈ Icc l d, Flow.Regular (P r) t
  rq : ∀ r ∈ Icc l d, Flow.Regular (Q r) t
  cs : ContinuousOn (fun r => Flow.slope (P r) t - Flow.slope (Q r) t) (Icc l d)
  cz : ContinuousOn (fun r => Flow.Z (P r) (Q r) t) (Icc l d)
  i₁ : IntervalIntegrable (fun r => k r * C₁ A B U V r) volume l d
  i₂ : IntervalIntegrable (fun r => k r * C₂ A B U V r) volume l d
  vp : ∀ r ∈ Ioo l d, Jet P r t (-k r / A r) (k r / A r ^ 3) (-3*k r / A r ^ 5)
  vq : ∀ r ∈ Ioo l d, Jet Q r t (k r / B r) (-k r / B r ^ 3) (3*k r / B r ^ 5)
  au : ∀ r ∈ Ioo l d, P r t = A r * U r
  bv : ∀ r ∈ Ioo l d, Q r t = B r * V r

theorem Lower.transport (D : Lower l d t A B U V k P Q) :
    Flow.Z (P l) (Q l) t = Flow.Z (P d) (Q d) t + 3 * (∫ x in l..d, k x * C₂ A B U V x) ∧
    deriv (Flow.ratioLog (P l) (Q l)) t =
      (Flow.slope (P d) t - Flow.slope (Q d) t) - ∫ x in l..d, k x * C₁ A B U V x := by
  have derivatives (r : ℝ) (hr : r ∈ Ioo l d) :
      HasDerivAt (fun x => Flow.slope (P x) t - Flow.slope (Q x) t)
        (k r * C₁ A B U V r) r ∧
      HasDerivAt (fun x => Flow.Z (P x) (Q x) t) (-(3 * (k r * C₂ A B U V r))) r := by
    have hnear := isOpen_Ioo.eventually_mem hr
    have hp := (D.vp r hr).trace (hnear.mono fun x hx => D.rp x (Ioo_subset_Icc_self hx))
    have hq := (D.vq r hr).trace (hnear.mono fun x hx => D.rq x (Ioo_subset_Icc_self hx))
    have ha : A r ≠ 0 := by
      have h := (D.rp r (Ioo_subset_Icc_self hr)).pos.ne'
      rw [D.au r hr] at h
      exact left_ne_zero_of_mul h
    have hb : B r ≠ 0 := by
      have h := (D.rq r (Ioo_subset_Icc_self hr)).pos.ne'
      rw [D.bv r hr] at h
      exact left_ne_zero_of_mul h
    constructor
    · convert! hp.1.fun_sub hq.1 using 1
      rw [D.au r hr, D.bv r hr]
      unfold C₁
      field_simp
      ring
    · convert! hp.2.fun_sub hq.2 using 1
      rw [D.au r hr, D.bv r hr]
      unfold C₂
      field_simp
      ring
  constructor
  · have h := neg_ftc D.ld.le D.cz (fun r hr => (derivatives r hr).2) (D.i₂.const_mul 3)
    rwa [intervalIntegral.integral_const_mul] at h
  · have hp := D.rp l ⟨le_rfl,D.ld.le⟩
    have hq := D.rq l ⟨le_rfl,D.ld.le⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.ld.le D.cs
      (fun r hr => (derivatives r hr).1) D.i₁
    rw [(Flow.ratioLog_derivative hp.first hq.first hp.pos.ne' hq.pos.ne').deriv, h]
    ring

/-- Local regularity on the ordinate chart, with the branch identity
imposed near the moving peak parameter at a fixed turn. -/
structure Turn (F : ℝ → ℝ → ℝ) (P p : ℝ → ℝ) (t r v κ : ℝ) : Prop where
  value : p t = r
  speed : HasDerivAt p v t
  matchP : P =ᶠ[𝓝 t] fun s => F (p s) s
  pc : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ p s
  fc : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (Function.uncurry F) (p s,s)
  stationary : ∀ᶠ s in 𝓝 t, HasDerivAt (fun z => F z s) 0 (p s)
  nc : DifferentiableAt ℝ (fun z : ℝ × ℝ => Flow.slope (F z.1) z.2) (r,t)
  regular : ∀ᶠ z in 𝓝 r, Flow.Regular (F z) t
  jet : ∃ a c, Jet F r t a κ c

theorem Turn.correction {X p : ℝ → ℝ} {r v κ : ℝ} (H : Turn F X p t r v κ) :
    Flow.slope X t = Flow.slope (F r) t ∧
    Flow.schwarz X t = Flow.schwarz (F r) t + κ * F r t * v := by
  have hn : Flow.slope X =ᶠ[𝓝 t] fun s => Flow.slope (F (p s)) s := by
    filter_upwards [H.matchP, H.matchP.deriv, H.pc, H.fc, H.stationary] with s hs ds hp hf hz
    have hm := Endpoint.moving_derivative hf.hasFDerivAt hp.hasDerivAt hz
    simp only [zero_mul, add_zero] at hm
    unfold Flow.slope
    rw [hs, ds]
    exact congrArg (fun b => b / F (p s) s) hm.deriv
  have hn0 := hn.eq_of_nhds
  rw [H.value] at hn0
  refine ⟨hn0, ?_⟩
  obtain ⟨a,c,hj⟩ := H.jet
  have hnj := H.nc
  have hdr := (hj.trace H.regular).1
  rw [← H.value] at hnj hdr
  have hm := Endpoint.moving_derivative hnj.hasFDerivAt H.speed hdr
  have he := (hm.congr_of_eventuallyEq hn).deriv
  rw [H.value] at he
  unfold Flow.schwarz
  rw [he, hn0]
  unfold Endpoint.partialT
  ring


structure Ordinate (d t : ℝ) (w dw y z : ℝ → ℝ) (P Q F : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) where
  p : ℝ → ℝ
  r : ℝ → ℝ
  plus : Turn F (P d) p t (y d) (U d) (w d)
  minus : Turn F (Q d) r t (z d) (-V d) (w d)
  ny : ContinuousOn (fun x => Flow.slope (F (y x)) t) (Icc d t)
  nz : ContinuousOn (fun x => Flow.slope (F (z x)) t) (Icc d t)
  sy : ContinuousOn (fun x => Flow.schwarz (F (y x)) t) (Icc d t)
  sz : ContinuousOn (fun x => Flow.schwarz (F (z x)) t) (Icc d t)
  fields : ∀ x ∈ Ioo d t, ∀ r ∈ ({y x,z x} : Set ℝ),
    (∀ᶠ v in 𝓝 r, Flow.Regular (F v) t) ∧ ∃ a, Jet F r t a (w x) (dw x)

theorem Ordinate.transport (O : Ordinate d t w dw y z P Q F U V)
    (H : Upper d t A B U V y z (fun r => F r t))
    (hw : ContinuousOn w (Icc d t)) (hdw : ContinuousOn dw (Icc d t)) :
    Flow.Z (P d) (Q d) t =
      w d * J A B U V d + ∫ x in d..t, dw x * J A B U V x ∧
    Flow.slope (P d) t - Flow.slope (Q d) t = ∫ x in d..t, w x * (U x + V x) := by
  let n := fun r => Flow.slope (F r) t
  let S := fun r => Flow.schwarz (F r) t
  have h (x : ℝ) (hx : x ∈ Ioo d t) (r : ℝ) (hr : r ∈ ({y x,z x} : Set ℝ)) :
      HasDerivAt n (w x * F r t) r ∧ HasDerivAt S (dw x * F r t ^ 2) r := by
    obtain ⟨reg, a, hj⟩ := O.fields x hx r hr
    exact hj.trace reg
  obtain ⟨hn,hS⟩ := H.trace (n := n) (S := S) O.ny O.nz O.sy O.sz hw hdw
    (fun x hx => h x hx (y x) (by simp)) (fun x hx => h x hx (z x) (by simp))
  obtain ⟨hy,hpy⟩ := O.plus.correction
  obtain ⟨hz,hpz⟩ := O.minus.correction
  have hd : d ∈ Ico d t := ⟨le_rfl,H.dt⟩
  constructor
  · unfold Flow.Z
    rw [hpy, hpz, H.au d hd, H.bv d hd, ← hS]
    unfold J S
    ring
  · rw [hy, hz]
    exact hn

theorem split_estimate (D : Lower l d t A B U V k P Q)
    (O : Ordinate d t w dw y z P Q F U V) (H : Upper d t A B U V y z (fun r => F r t))
    (hdm : d ≤ m) (hmt : m ≤ t)
    (hw : ContinuousOn w (Icc d t)) (hdw : ContinuousOn dw (Icc d t))
    (hwneg : ∀ x ∈ Ioo d m, w x ≤ 0)
    (h₁ : 0 < ∫ x in l..d, k x * C₁ A B U V x) :
    0 < (∫ x in m..t, w x * (U x + V x)) - (∫ x in d..m, -w x * V x) -
      deriv (Flow.ratioLog (P l) (Q l)) t := by
  obtain ⟨hu,hv,_⟩ := H.integrable
  have ki := (hu.add hv).continuousOn_mul (g := w) (by rwa [uIcc_of_le H.dt.le])
  have vi := hv.continuousOn_mul (g := -w) (by rw [uIcc_of_le H.dt.le]; exact hw.neg)
  have ku := sub_integrable ki le_rfl hdm hmt
  have kv := sub_integrable vi le_rfl hdm hmt
  have he := intervalIntegral.integral_add_adjacent_intervals ku
    (sub_integrable ki hdm hmt le_rfl)
  have hle : (∫ x in d..m, w x * (U x + V x)) ≤ ∫ x in d..m, -(-w x * V x) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hdm ku kv.neg ?_
    intro x hx
    have hx' : x ∈ Ico d t := ⟨hx.1.le,hx.2.trans_le hmt⟩
    linarith only [mul_nonpos_of_nonpos_of_nonneg (hwneg x hx) (H.up x hx').le]
  rw [intervalIntegral.integral_neg] at hle
  rw [D.transport.2, (O.transport H hw hdw).2, ← he]
  linarith only [hle,h₁]

/-- The endpoint integral identities require no extension of U and V
to t. The continuous quantities there are the two traces of ξ. -/
theorem Upper.products (H : Upper d t A B U V y z ξ)
    (hdm : d ≤ m) (hst : s ≤ t) (hc : ContinuousOn q (Icc d s))
    (hcut : s = t ∨ q s = 0)
    (hmin : ∀ x ∈ Ioo m s, q s ≤ q x)
    (hp : ∀ x ∈ Ioo m s, HasDerivAt (fun r => A r * U r) (q x * U x) x)
    (hn : ∀ x ∈ Ioo m s, HasDerivAt (fun r => B r * V r) (-(q x * V x)) x)
    (x : ℝ) (hx : x ∈ Ioo m s) :
    q s * (∫ u in x..s, U u) < ξ (z s) ∧
      B x * V x = ξ (z s) + ∫ u in x..s, q u * V u := by
  have hdx := hdm.trans hx.1.le
  have hxt : x ∈ Ico d t := ⟨hdx,hx.2.trans_le hst⟩
  have sub : Icc x s ⊆ Icc d t := Icc_subset_Icc hdx hst
  have hq : ContinuousOn q (uIcc x s) := by
    rw [uIcc_of_le hx.2.le]
    exact hc.mono (Icc_subset_Icc hdx le_rfl)
  obtain ⟨hu,hv,_⟩ := H.integrable
  have hi := sub_integrable hu hdx hx.2.le hst
  have hi' := sub_integrable hv hdx hx.2.le hst
  have hy (u : ℝ) (h : u ∈ Ioo x s) : HasDerivAt (ξ ∘ y) (q u * U u) u := by
    apply (hp u ⟨hx.1.trans h.1,h.2⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem h] with r hr
    exact H.au r ⟨hdx.trans hr.1.le,hr.2.trans_le hst⟩
  have hz (u : ℝ) (h : u ∈ Ioo x s) : HasDerivAt (ξ ∘ z) (-(q u * V u)) u := by
    apply (hn u ⟨hx.1.trans h.1,h.2⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem h] with r hr
    exact H.bv r ⟨hdx.trans hr.1.le,hr.2.trans_le hst⟩
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le
    (H.py.mono sub) hy (hi.continuousOn_mul hq)
  have h₂ := neg_ftc hx.2.le (H.pz.mono sub) hz (hi'.continuousOn_mul hq)
  simp only [Function.comp_apply,H.au x hxt,H.bv x hxt] at h₁ h₂
  refine ⟨?_, h₂⟩
  rcases hst.eq_or_lt with he | hs
  · have hle : (∫ u in x..s, q s * U u) ≤ (∫ u in x..s, q u * U u) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hx.2.le
        (hi.const_mul (q s)) (hi.continuousOn_mul hq) ?_
      intro r hr
      exact mul_le_mul_of_nonneg_right (hmin r ⟨hx.1.trans hr.1,hr.2⟩)
        (H.up r ⟨hdx.trans hr.1.le,hr.2.trans_le hst⟩).le
    rw [intervalIntegral.integral_const_mul] at hle
    have meet : y s = z s := by rw [he, H.meet]
    rw [meet] at h₁
    linarith only [hle,h₁,mul_pos (H.ap x hxt) (H.up x hxt)]
  · have hs' : s ∈ Ico d t := ⟨hdx.trans hx.2.le,hs⟩
    rw [hcut.resolve_left hs.ne, zero_mul, H.bv s hs']
    exact mul_pos (H.bp s hs') (H.vp s hs')


/-- The four height laws at a fixed peak. -/
structure Rates (d t : ℝ) (A B U V k : ℝ → ℝ) : Prop where
  da : ∀ x ∈ Ico d t, HasDerivAt A (-1 / A x - k x) x
  db : ∀ x ∈ Ico d t, HasDerivAt B (-1 / B x + k x) x
  du : ∀ x ∈ Ico d t, HasDerivAt U (U x / A x ^ 2) x
  dv : ∀ x ∈ Ico d t, HasDerivAt V (V x / B x ^ 2) x

theorem Rates.of_inverse {X Y G H : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Ico d t, ∃ p r,
      Inverse.Laws X G x t (k x) p ∧ Inverse.Laws Y H x t (-k x) r) :
    Rates d t (fun x => X x t) (fun x => Y x t) (fun x => G x t) (fun x => H x t) k := by
  constructor
  · intro x hx
    obtain ⟨_,_,hp,_⟩ := h x hx
    exact hp.height
  · intro x hx
    obtain ⟨_,_,_,hm⟩ := h x hx
    simpa only [sub_neg_eq_add] using hm.height
  · intro x hx
    obtain ⟨_,_,hp,_⟩ := h x hx
    exact hp.variation
  · intro x hx
    obtain ⟨_,_,_,hm⟩ := h x hx
    exact hm.variation

theorem Rates.jD (R : Rates d t A B U V k) (H : Upper d t A B U V y z ξ)
    (hx : x ∈ Ico d t) :
    HasDerivAt (J A B U V)
      ((1 / A x - k x) * U x^2 + (1 / B x + k x) * V x^2) x := by
  have ha := H.ap x hx
  have hb := H.bp x hx
  unfold J
  simp_rw [sq]
  convert! ((R.da x hx).mul ((R.du x hx).mul (R.du x hx))).add
    ((R.db x hx).mul ((R.dv x hx).mul (R.dv x hx))) using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem Rates.products (R : Rates d t A B U V k) (H : Upper d t A B U V y z ξ)
    (hdm : d ≤ m) (hst : s ≤ t) (hc : ContinuousOn (-k) (Icc d s))
    (hcut : s = t ∨ (-k) s = 0) (hmin : ∀ x ∈ Ioo m s, (-k) s ≤ (-k) x)
    (x : ℝ) (hx : x ∈ Ioo m s) :
    (-k) s * (∫ u in x..s, U u) < ξ (z s) ∧
      B x * V x = ξ (z s) + ∫ u in x..s, (-k) u * V u := by
  refine H.products hdm hst hc hcut hmin ?_ ?_ x hx
  · intro r hr
    have hr' : r ∈ Ico d t := ⟨hdm.trans hr.1.le,hr.2.trans_le hst⟩
    have ha := H.ap r hr'
    convert! (R.da r hr').mul (R.du r hr') using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  · intro r hr
    have hr' : r ∈ Ico d t := ⟨hdm.trans hr.1.le,hr.2.trans_le hst⟩
    have hb := H.bp r hr'
    convert! (R.db r hr').mul (R.dv r hr') using 1
    simp only [Pi.neg_apply]
    field_simp
    ring

theorem Rates.vmin (R : Rates d t A B U V k) (H : Upper d t A B U V y z ξ)
    (hdm : d ≤ m) (hmt : m < t) (hx : x ∈ Ioo m t) : V m ≤ V x := by
  have mono : StrictMonoOn V (Ico d t) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun r hr =>
      (R.dv r hr).continuousAt.continuousWithinAt)
    intro r hr
    have he := interior_subset hr
    rw [(R.dv r he).deriv]
    exact div_pos (H.vp r he) (pow_pos (H.bp r he) 2)
  exact (mono ⟨hdm,hmt⟩ ⟨hdm.trans hx.1.le,hx.2⟩ hx.1).le


/-- Assemble all comparison inputs from the low and high jets, branch
rates and two positive paired integrals. In particular no integral
formula for the Schwarzian or the slope is assumed. -/
def assemble (D : Lower l d t A B U V k P Q)
    (O : Ordinate d t w dw y z P Q F U V) (H : Upper d t A B U V y z (fun r => F r t))
    (R : Rates d t A B U V k) (G : Profile.ScalarData d m t s (-k) (-w) w dw)
    (h₁ : 0 < ∫ x in l..d, k x * C₁ A B U V x)
    (h₂ : 0 < ∫ x in l..d, k x * C₂ A B U V x) :
    ArcData d m t (Flow.Z (P l) (Q l) t) (deriv (Flow.ratioLog (P l) (Q l)) t) := by
  have hmt := G.ms.trans_le G.st
  have f (r : ℝ) (hr : r ∈ Icc d m) : r ∈ Ico d t := ⟨hr.1,hr.2.trans_lt hmt⟩
  have hsub : Icc d m ⊆ Icc d s := Icc_subset_Icc le_rfl G.ms.le
  have g (r : ℝ) (hr : r ∈ Ico d s) : r ∈ Ico d t := ⟨hr.1,hr.2.trans_le G.st⟩
  have h (r : ℝ) (hr : r ∈ Ioo m s) : r ∈ Ico d t :=
    g r ⟨(G.dm.trans hr.1).le, hr.2⟩
  have h' (r : ℝ) (hr : r ∈ Ioo d m) : r ∈ Ico d t := f r (Ioo_subset_Icc_self hr)
  have ca : ContinuousOn A (Icc d m) :=
    fun r hr => (R.da r (f r hr)).continuousAt.continuousWithinAt
  have cb : ContinuousOn B (Icc d m) :=
    fun r hr => (R.db r (f r hr)).continuousAt.continuousWithinAt
  have cu : ContinuousOn U (Icc d m) :=
    fun r hr => (R.du r (f r hr)).continuousAt.continuousWithinAt
  have cv : ContinuousOn V (Icc d m) :=
    fun r hr => (R.dv r (f r hr)).continuousAt.continuousWithinAt
  have ck := G.qC.mono hsub
  have p₁ := (continuousOn_const (c := (1 : ℝ))).div ca (fun r hr => (H.ap r (f r hr)).ne')
  have p₂ := (continuousOn_const (c := (1 : ℝ))).div cb (fun r hr => (H.bp r (f r hr)).ne')
  have hpr := R.products H G.dm.le G.st G.qC G.cut G.qmin
  obtain ⟨hu,hv,hj⟩ := H.integrable
  have ki := (hu.add hv).continuousOn_mul (g := w) (by rw [uIcc_of_le H.dt.le]; exact G.wC_full)
  have ji := hj.continuousOn_mul (g := dw) (by rw [uIcc_of_le H.dt.le]; exact G.dwC_full)
  refine {
    s := s, dm := G.dm, ms := G.ms, st := G.st
    q := -k, dq := -w, V := V, dV := fun x => V x / B x ^ 2
    U := U, A := A, B := B, J := J A B U V
    dJ := fun x => (1 / A x + (-k) x)*U x^2 + (1 / B x - (-k) x)*V x^2
    w := w, dw := dw, H₂ := ∫ x in l..d, k x * C₂ A B U V x
    Zd := Flow.Z (P d) (Q d) t
    hPair := h₂, hTransport := D.transport.1, hZ := ?_, hSplit := ?_
    qC := G.qC, dqC := G.dqC, dwC := G.dwC, wC := G.wC, VC := cv
    JC := (ca.mul (cu.pow 2)).add (cb.mul (cv.pow 2))
    dJC := ((p₁.add ck).mul (cu.pow 2)).add ((p₂.sub ck).mul (cv.pow 2))
    dqm := G.dqm, wm := G.wm, qD := G.qD, qD2 := G.qD2
    vD := fun x hx => R.dv x (h' x hx), jD := ?_
    wD := G.wD, qRight := G.qRight, q0 := G.q0, dq0 := G.dq0, dqPos := G.dqPos
    dV0 := fun x hx => (div_pos (H.vp x (h' x hx)) (pow_pos (H.bp x (h' x hx)) 2)).le
    Vpos := fun x hx => H.vp x (f x hx)
    Apos := fun x hx => H.ap x (g x hx), Bpos := fun x hx => H.bp x (g x hx)
    Upos := fun x hx => H.up x (h x hx), dwpos := G.dwpos
    djEq := fun _ _ => rfl, jEq := fun _ _ => rfl, cut := G.cut, delta := G.delta, qmin := G.qmin
    vmin := fun x hx => R.vmin H G.dm.le hmt ⟨hx.1, hx.2.trans_le G.st⟩
    tail := ?_, Ui := sub_integrable hu G.dm.le G.ms.le G.st
    Vi := sub_integrable hv G.dm.le G.ms.le G.st
    RC := fun x hx => ((R.du x (h x hx)).continuousAt.add
      (R.dv x (h x hx)).continuousAt).continuousWithinAt
    Ki := sub_integrable ki G.dm.le hmt.le le_rfl, Ji := sub_integrable ji G.dm.le hmt.le le_rfl
    endBV := F (z s) t
    endU := fun x hx => (hpr x hx).1, prodB := fun x hx => (hpr x hx).2 }
  · simpa only [Pi.neg_apply, neg_mul, neg_neg] using (O.transport H G.wC_full G.dwC_full).1
  · exact split_estimate D O H G.dm.le hmt.le G.wC_full G.dwC_full
      (fun x hx => neg_nonneg.mp (G.dq0 x (Ioo_subset_Icc_self hx))) h₁
  · intro x hx
    simp only [Pi.neg_apply, ← sub_eq_add_neg, sub_neg_eq_add]
    exact R.jD H (h' x hx)
  · intro x hx
    have hx' : x ∈ Ico d t := ⟨((G.dm.trans G.ms).trans hx.1).le,hx.2⟩
    exact mul_nonneg (G.tail x hx).le (add_nonneg
      (mul_nonneg (H.ap x hx').le (sq_nonneg _))
      (mul_nonneg (H.bp x hx').le (sq_nonneg _)))


/-- Parameter derivative at fixed ordinate or fixed height. -/
def peak (P : ℝ → ℝ → ℝ) (x : ℝ) : ℝ → ℝ := deriv (P x)

theorem peak_Cn {n : ℕ} (hp : ContDiffAt ℝ (↑n + 1) (Function.uncurry P) (x,t)) :
    ContDiffAt ℝ n (Function.uncurry (peak P)) (x,t) := by
  let D := fderiv ℝ (Function.uncurry P)
  have hd : ContDiffAt ℝ n D (x,t) := hp.fderiv_right (m := n) le_rfl
  have hc : ContDiffAt ℝ n (fun z => D z (0,1)) (x,t) :=
    hd.clm_apply (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hp.eventually (by simp)] with z hz
  have he : HasDerivAt (P z.1) (D z (0,1)) z.2 :=
    (hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
  exact he.deriv

theorem peak_diff (hp : ContDiffAt ℝ 2 (Function.uncurry P) (x,t)) :
    DifferentiableAt ℝ (P x) t :=
  DifferentiableAt.comp (g := Function.uncurry P) t (hp.differentiableAt two_ne_zero)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).differentiableAt

/-- Twice commute the variation equation with the peak derivative.
The coefficients α and β are the first two spatial derivatives of
the vector field, evaluated on the trajectory. -/
theorem Jet.of_first {α β : ℝ → ℝ}
    (hp : ContDiffAt ℝ 3 (Function.uncurry P) (x,t))
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => P r s) (α s * P x s) x)
    (ha : ∀ᶠ s in 𝓝 t, HasDerivAt α (β s * P x s) s)
    (hb : HasDerivAt β (c * P x t) t) :
    Jet P x t (α t) (β t) c := by
  have hP : ContDiffAt ℝ 2 (Function.uncurry P) (x,t) := hp.of_le (by norm_num)
  have hR := peak_Cn (n := 2) hp
  have hc : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have h₂ : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => peak P r s)
      (α s * peak P x s + β s * P x s ^ 2) x := by
    filter_upwards [hc.eventually (hP.eventually (by simp)), eventually_eventually_nhds.mpr hode,
      ha] with s hs he hat
    have hg : (fun u => deriv (fun r => P r u) x) =ᶠ[𝓝 s] fun u => α u * P x u :=
      he.mono fun _ h => h.deriv
    have hh := (hat.fun_mul (peak_diff hs).hasDerivAt).congr_of_eventuallyEq hg
    convert! Inverse.mixed_partial hs using 1
    rw [hh.deriv]
    unfold peak
    ring
  refine ⟨hode.self_of_nhds,h₂.self_of_nhds,?_⟩
  have hg : (fun u => deriv (fun r => peak P r u) x) =ᶠ[𝓝 t]
      fun u => α u * peak P x u + β u * P x u ^ 2 :=
    h₂.mono fun _ h => h.deriv
  have hh := ((ha.self_of_nhds.fun_mul (peak_diff hR).hasDerivAt).fun_add
    (hb.fun_mul ((peak_diff hP).hasDerivAt.pow 2))).congr_of_eventuallyEq hg
  convert! Inverse.mixed_partial hR using 1
  rw [hh.deriv]
  unfold peak
  norm_num
  ring

theorem Jet.of_distance {X : ℝ → ℝ} {κ : ℝ}
    (hp : ContDiffAt ℝ 3 (Function.uncurry P) (x,t))
    (hx : ∀ᶠ s in 𝓝 t, X s ≠ 0 ∧ DifferentiableAt ℝ X s ∧
      P x s = X s * deriv X s ∧ HasDerivAt (fun r => P r s) (-κ * deriv X s) x) :
    Jet P x t (-κ / X t) (κ / X t ^ 3) (-3 * κ / X t ^ 5) := by
  apply Jet.of_first (α := fun s => -κ / X s) (β := fun s => κ / X s ^ 3) hp
  · filter_upwards [hx] with s hs
    obtain ⟨hne,_,he,hd⟩ := hs
    convert! hd using 1
    rw [he]
    field_simp
  · filter_upwards [hx] with s hs
    obtain ⟨hne,hd,he,_⟩ := hs
    convert! (hasDerivAt_const s (-κ)).div hd.hasDerivAt hne using 1
    rw [he]
    field_simp
    ring
  · obtain ⟨hne,hd,he,_⟩ := hx.self_of_nhds
    convert! (hasDerivAt_const t κ).div (hd.hasDerivAt.pow 3) (pow_ne_zero _ hne) using 1
    rw [he]
    norm_num
    field_simp



/-- The variation equations for a branch follow from its ordinary
height, speed and parameter equations, with either sign of κ. -/
theorem Jet.of_laws {X W : ℝ → ℝ → ℝ} {κ : ℝ}
    (hp : ContDiffAt ℝ 3 (Function.uncurry (fun r s => X r s * W r s)) (x,t))
    (hx : ∀ᶠ s in 𝓝 t, X x s ≠ 0 ∧ ∃ ξ, Inverse.Laws X W x s κ ξ) :
    Jet (fun r s => X r s * W r s) x t
      (-κ / X x t) (κ / X x t ^ 3) (-3 * κ / X x t ^ 5) := by
  apply Jet.of_distance (X := X x) hp
  filter_upwards [hx] with s hs
  obtain ⟨hne,ξ,h⟩ := hs
  refine ⟨hne,h.peak.differentiableAt,by rw [h.peak.deriv],?_⟩
  convert! h.height.fun_mul h.variation using 1
  rw [h.peak.deriv]
  field_simp
  ring

/-- For u_y = φ(u)-y the coefficients are φ', φ'', φ''' evaluated
along the flow. Only a first-order ODE and smoothness are used. -/
theorem Jet.of_flow {u : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x,t))
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => u r s) (φ (u x s) - x) x)
    (hφ : ∀ᶠ s in 𝓝 t, HasDerivAt φ (k (u x s)) (u x s))
    (hk : ∀ᶠ s in 𝓝 t, HasDerivAt k (w (u x s)) (u x s))
    (hw : HasDerivAt w (dw (u x t)) (u x t)) :
    Jet (peak u) x t (k (u x t)) (w (u x t)) (dw (u x t)) := by
  have hc : ContDiffAt ℝ 2 (Function.uncurry u) (x,t) := hu.of_le (by norm_num)
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  apply Jet.of_first (α := fun s => k (u x s)) (β := fun s => w (u x s))
    (peak_Cn (n := 3) hu)
  · filter_upwards [ht.eventually (hc.eventually (by simp)),
      eventually_eventually_nhds.mpr hode,hφ] with s hs he h
    exact Inverse.first_variation hs he h
  · filter_upwards [ht.eventually (hc.eventually (by simp)),hk] with s hs h
    exact h.comp s (peak_diff hs).hasDerivAt
  · exact hw.comp t (peak_diff hc).hasDerivAt


/-- Interior smoothness of the peak derivative, as opposed to any
assumption about its transported Schwarzian. -/
structure Smooth (P : ℝ → ℝ → ℝ) (x t : ℝ) : Prop where
  c : ContDiffAt ℝ 3 (Function.uncurry P) (x,t)
  pos : 0 < P x t

theorem Smooth.regular (h : Smooth P x t) : Flow.Regular (P x) t := by
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hc : ContDiffAt ℝ 2 (Function.uncurry P) (x,t) := h.c.of_le (by norm_num)
  refine ⟨h.pos,?_,peak_diff (peak_Cn (n := 2) h.c)⟩
  filter_upwards [ht.eventually (hc.eventually (by simp))] with s hs
  exact peak_diff hs

theorem Smooth.near (h : Smooth P x t) : ∀ᶠ r in 𝓝 x, Flow.Regular (P r) t := by
  have hr : Tendsto (fun r => (r,t)) (𝓝 x) (𝓝 (x,t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have he : ∀ᶠ p in 𝓝 (x,t), 0 < Function.uncurry P p :=
    h.c.continuousAt.eventually (Ioi_mem_nhds h.pos)
  filter_upwards [hr.eventually (h.c.eventually (by simp)),hr.eventually he] with r hc hp
  exact Smooth.regular ⟨hc,hp⟩

theorem Smooth.slope (h : Smooth P x t) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => Flow.slope (P z.1) z.2) (x,t) := by
  change DifferentiableAt ℝ (Function.uncurry (peak P) / Function.uncurry P) (x,t)
  rw [div_eq_mul_inv]
  exact ((peak_Cn (n := 2) h.c).differentiableAt two_ne_zero).mul
    ((h.c.differentiableAt (by norm_num)).inv (show Function.uncurry P (x,t) ≠ 0 from h.pos.ne'))

theorem Smooth.traces (h : Smooth P x t) :
    ContinuousAt (fun r => Flow.slope (P r) t) x ∧
    ContinuousAt (fun r => Flow.schwarz (P r) t) x := by
  have hr : ContinuousAt (fun r => (r,t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hc : ContinuousAt (fun r => P r t) x := h.c.continuousAt.tendsto.comp hr.tendsto
  have h₁ : ContinuousAt (fun r => peak P r t) x :=
    (peak_Cn (n := 2) h.c).continuousAt.tendsto.comp hr.tendsto
  have h₂ : ContinuousAt (fun r => peak (peak P) r t) x :=
    (peak_Cn (n := 1) (peak_Cn (n := 2) h.c)).continuousAt.tendsto.comp hr.tendsto
  have hn := h₁.div hc h.pos.ne'
  refine ⟨hn,?_⟩
  have hs := (h₂.div hc h.pos.ne').sub
    (continuousAt_const (y := (3 : ℝ) / 2) |>.mul (hn.pow 2))
  apply hs.congr
  filter_upwards [h.near] with r hp
  exact (Flow.schwarz_as_jet hp).symm


variable {u : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {r v : ℝ}

/-- Local inverse ordinate flow around a point of height x. -/
structure Chart (u : ℝ → ℝ → ℝ) (φ k w dw : ℝ → ℝ) (x r t : ℝ) : Prop where
  value : u r t = x
  smooth : ContDiffAt ℝ 4 (Function.uncurry u) (r,t)
  ode : ∀ᶠ z : ℝ × ℝ in 𝓝 (r,t),
    HasDerivAt (fun a => u a z.2) (φ (u z.1 z.2) - z.1) z.1
  profile : ∀ᶠ h in 𝓝 x, HasDerivAt φ (k h) h
  first : ∀ᶠ h in 𝓝 x, HasDerivAt k (w h) h
  second : HasDerivAt w (dw x) x

theorem Chart.jet (h : Chart u φ k w dw x r t) :
    Jet (peak u) r t (k x) (w x) (dw x) := by
  have ht : Tendsto (fun s => (r,s)) (𝓝 t) (𝓝 (r,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hh : Tendsto (u r) (𝓝 t) (𝓝 x) := by
    rw [← h.value]
    exact h.smooth.continuousAt.tendsto.comp ht
  have hj := Jet.of_flow h.smooth (ht.eventually h.ode) (hh.eventually h.profile)
    (hh.eventually h.first) (dw := dw) (by rw [h.value]; exact h.second)
  rwa [h.value] at hj

/-- The mixed derivative at the moving endpoints vanishes because
k(d)=0. This step is needed before differentiating the slope. -/
theorem Chart.turn {X p : ℝ → ℝ} (h : Chart u φ k w dw d r t)
    (hk : k d = 0) (hp : 0 < peak u r t)
    (hv : p t = r) (hs : HasDerivAt p v t)
    (hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ p s)
    (hu : ∀ᶠ s in 𝓝 t, u (p s) s = d)
    (he : X =ᶠ[𝓝 t] fun s => peak u (p s) s) :
    Turn (peak u) X p t r v (w d) := by
  have ht : Tendsto (fun s => (p s,s)) (𝓝 t) (𝓝 (r,t)) := by
    rw [← hv]
    exact (hs.continuousAt.prodMk continuousAt_id).tendsto
  have a : Smooth (peak u) r t := ⟨peak_Cn (n := 3) h.smooth,hp⟩
  refine ⟨hv,hs,he,hd,?_,?_,a.slope,a.near,⟨_,_,h.jet⟩⟩
  · filter_upwards [ht.eventually (a.c.eventually (by simp))] with s hc
    exact hc.differentiableAt (by norm_num)
  · have hc : ContDiffAt ℝ 2 (Function.uncurry u) (r,t) := h.smooth.of_le (by norm_num)
    filter_upwards [ht.eventually (hc.eventually (by simp)),hu,
      ht.eventually (eventually_eventually_nhds.mpr h.ode)] with s hcs hv' ho
    have ht' : Tendsto (fun a => (p s,a)) (𝓝 s) (𝓝 (p s,s)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    have hφ : HasDerivAt φ (k d) (u (p s) s) := by rw [hv']; exact h.profile.self_of_nhds
    have hh := Inverse.first_variation hcs (ht'.eventually ho) hφ
    rw [hk,zero_mul] at hh
    exact hh


theorem Upper.positive (H : Upper d t A B U V y z ξ)
    (hx : x ∈ Icc d t) (hr : r ∈ ({y x,z x} : Set ℝ)) : 0 < ξ r := by
  rcases hx.2.eq_or_lt with he|ht
  · rw [he, H.meet] at hr
    simp only [mem_insert_iff,mem_singleton_iff,or_self] at hr
    rw [hr, ← H.meet,H.unit]
    exact one_pos
  · have h : x ∈ Ico d t := ⟨hx.1,ht⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · rw [H.au x h]
      exact mul_pos (H.ap x h) (H.up x h)
    · rw [H.bv x h]
      exact mul_pos (H.bp x h) (H.vp x h)

structure Matching (u : ℝ → ℝ → ℝ) (X p : ℝ → ℝ) (d t r v : ℝ) : Prop where
  value : p t = r
  speed : HasDerivAt p v t
  near : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ p s
  inverse : ∀ᶠ s in 𝓝 t, u (p s) s = d
  eqn : X =ᶠ[𝓝 t] fun s => peak u (p s) s

def Ordinate.of_chart {p b : ℝ → ℝ}
    (H : Upper d t A B U V y z (fun r => peak u r t))
    (hc : ∀ x ∈ Icc d t, ∀ r ∈ ({y x,z x} : Set ℝ), Chart u φ k w dw x r t)
    (hk : k d = 0)
    (hp : Matching u (P d) p d t (y d) (U d))
    (hb : Matching u (Q d) b d t (z d) (-V d)) :
    Ordinate d t w dw y z P Q (peak u) U V := by
  have hs (x : ℝ) (hx : x ∈ Icc d t) (r : ℝ) (hr : r ∈ ({y x,z x} : Set ℝ)) :
      Smooth (peak u) r t :=
    ⟨peak_Cn (n := 3) (hc x hx r hr).smooth,H.positive hx hr⟩
  have hd : d ∈ Icc d t := ⟨le_rfl,H.dt.le⟩
  refine ⟨p,b,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hc d hd (y d) (by simp)).turn hk (H.positive hd (by simp))
      hp.value hp.speed hp.near hp.inverse hp.eqn
  · exact (hc d hd (z d) (by simp)).turn hk (H.positive hd (by simp))
      hb.value hb.speed hb.near hb.inverse hb.eqn
  · exact fun x hx => ((hs x hx (y x) (by simp)).traces.1).comp_continuousWithinAt (H.yc x hx)
  · exact fun x hx => ((hs x hx (z x) (by simp)).traces.1).comp_continuousWithinAt (H.zc x hx)
  · exact fun x hx => ((hs x hx (y x) (by simp)).traces.2).comp_continuousWithinAt (H.yc x hx)
  · exact fun x hx => ((hs x hx (z x) (by simp)).traces.2).comp_continuousWithinAt (H.zc x hx)
  · intro x hx r hr
    exact ⟨(hs x (Ioo_subset_Icc_self hx) r hr).near,_,
      (hc x (Ioo_subset_Icc_self hx) r hr).jet⟩


/-- The lower endpoint may be singular as a function of height.
Only the first three peak derivatives of its energy are needed there. -/
def velocity (X W : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ := X x s * W x s

structure Panel (l d t : ℝ) (X W : ℝ → ℝ → ℝ) (k : ℝ → ℝ) : Prop where
  reg : ∀ r ∈ Icc l d, Flow.Regular (velocity X W r) t
  c₀ : ContinuousOn (fun r => velocity X W r t) (Icc l d)
  c₁ : ContinuousOn (fun r => peak (velocity X W) r t) (Icc l d)
  c₂ : ContinuousOn (fun r => peak (peak (velocity X W)) r t) (Icc l d)
  smooth : ∀ r ∈ Ioo l d, ContDiffAt ℝ 3 (Function.uncurry (velocity X W)) (r,t)
  laws : ∀ r ∈ Ioo l d, ∀ᶠ s in 𝓝 t,
    X r s ≠ 0 ∧ ∃ ξ, Inverse.Laws X W r s (k r) ξ

variable {X Y G W : ℝ → ℝ → ℝ}

theorem Panel.traces (h : Panel l d t X W k) :
    ContinuousOn (fun r => Flow.slope (velocity X W r) t) (Icc l d) ∧
    ContinuousOn (fun r => Flow.schwarz (velocity X W r) t) (Icc l d) := by
  have hp (r : ℝ) (hr : r ∈ Icc l d) : velocity X W r t ≠ 0 := (h.reg r hr).pos.ne'
  have hn := h.c₁.div h.c₀ hp
  have hs := (h.c₂.div h.c₀ hp).sub
    ((continuousOn_const (c := (3 : ℝ) / 2)).mul (hn.pow 2))
  refine ⟨hn,hs.congr ?_⟩
  exact fun r hr => Flow.schwarz_as_jet (h.reg r hr)

theorem Lower.of_panels (hld : l < d) (hp : Panel l d t X W k) (hq : Panel l d t Y G (-k))
    (h₁ : 0 < ∫ x in l..d, k x * C₁ (fun r => X r t) (fun r => Y r t)
      (fun r => W r t) (fun r => G r t) x)
    (h₂ : 0 < ∫ x in l..d, k x * C₂ (fun r => X r t) (fun r => Y r t)
      (fun r => W r t) (fun r => G r t) x) :
    Lower l d t (fun r => X r t) (fun r => Y r t) (fun r => W r t) (fun r => G r t)
      k (velocity X W) (velocity Y G) := by
  refine ⟨hld,hp.reg,hq.reg,hp.traces.1.sub hq.traces.1,hp.traces.2.sub hq.traces.2,
    ?_,?_,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact of_not_not fun hi => h₁.ne' (intervalIntegral.integral_undef hi)
  · exact of_not_not fun hi => h₂.ne' (intervalIntegral.integral_undef hi)
  · intro r hr
    exact Jet.of_laws (κ := k r) (X := X) (W := W) (hp.smooth r hr) (hp.laws r hr)
  · intro r hr
    have h := Jet.of_laws (κ := (-k) r) (X := Y) (W := G) (hq.smooth r hr) (hq.laws r hr)
    simp only [Pi.neg_apply,neg_neg,neg_mul,mul_neg] at h
    exact h


/-- Differentiate the level identity u(p(s),s)=d on its own chart.
The endpoint speed is (p-φ(d))p′ on either oriented branch. -/
theorem Matching.of_level {p R : ℝ → ℝ}
    (h : Chart u φ k w dw d r t) (hv : p t = r)
    (h₁ : ∀ᶠ s in 𝓝 t, HasDerivAt p (R s) s)
    (h₂ : ∀ᶠ s in 𝓝 t, u (p s) s = d) :
    Matching u (fun s => (p s - φ d) * R s) p d t r (R t) := by
  refine ⟨hv,h₁.self_of_nhds,h₁.mono (fun _ h => h.differentiableAt),h₂,?_⟩
  have ht : Tendsto (fun s => (p s,s)) (𝓝 t) (𝓝 (r,t)) := by
    rw [← hv]
    exact (h₁.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto
  filter_upwards [h₁, eventually_eventually_nhds.mpr h₂,
    ht.eventually (h.smooth.eventually (by simp)), ht.eventually h.ode] with s hs hnear hc ho
  have hm := Endpoint.moving_derivative
    (hc.differentiableAt (by norm_num)).hasFDerivAt hs ho
  have he : (fun a => u (p a) a) =ᶠ[𝓝 s] fun _ => d := hnear
  have hz := hm.unique ((hasDerivAt_const s d).congr_of_eventuallyEq he)
  change peak u (p s) s + (φ (u (p s) s) - p s) * R s = 0 at hz
  rw [hnear.self_of_nhds] at hz
  linarith


/-- Joint form of the two comparison transports. All derivatives of
the variation and the moving-endpoint correction are derived internally.
The first-order height laws may be obtained from Inverse.laws_of_flow. -/
def assemble_of_flow {p b : ℝ → ℝ}
    (hld : l < d) (hp : Panel l d t X W k) (hq : Panel l d t Y G (-k))
    (H : Upper d t (fun r => X r t) (fun r => Y r t)
      (fun r => W r t) (fun r => G r t) y z (fun r => peak u r t))
    (hc : ∀ x ∈ Icc d t, ∀ r ∈ ({y x,z x} : Set ℝ), Chart u φ k w dw x r t)
    (hk : k d = 0)
    (hplus : Matching u (velocity X W d) p d t (y d) (W d t))
    (hminus : Matching u (velocity Y G d) b d t (z d) (-G d t))
    (hr : ∀ x ∈ Ico d t, ∃ α β,
      Inverse.Laws X W x t (k x) α ∧ Inverse.Laws Y G x t (-k x) β)
    (S : Profile.ScalarData d m t s (-k) (-w) w dw)
    (h₁ : 0 < ∫ x in l..d, k x * C₁ (fun r => X r t) (fun r => Y r t)
      (fun r => W r t) (fun r => G r t) x)
    (h₂ : 0 < ∫ x in l..d, k x * C₂ (fun r => X r t) (fun r => Y r t)
      (fun r => W r t) (fun r => G r t) x) :
    ArcData d m t (Flow.Z (velocity X W l) (velocity Y G l) t)
      (deriv (Flow.ratioLog (velocity X W l) (velocity Y G l)) t) :=
  assemble (Lower.of_panels hld hp hq h₁ h₂)
    (Ordinate.of_chart H hc hk hplus hminus) H (Rates.of_inverse hr) S h₁ h₂


/-- A normalized first variation stays positive along the whole upper
height interval, even if the inverse speed is unbounded at t. -/
theorem Chart.follow {D : ℝ → ℝ}
    (h : ∀ x ∈ Icc d t, Chart u φ k w dw x (y x) t)
    (hy : ContinuousOn y (Icc d t))
    (hd : ∀ x ∈ Ioo d t, HasDerivAt y (D x) x)
    (hi : IntervalIntegrable D volume d t) (hc : ContinuousOn D (Ioo d t))
    (he : peak u (y t) t = 1) :
    ContinuousOn (fun x => peak u (y x) t) (Icc d t) ∧
    ∀ x ∈ Ico d t, 0 < peak u (y x) t := by
  have hp : ContinuousOn (fun x => peak u (y x) t) (Icc d t) := by
    intro a ha
    have hh := (peak_Cn (n := 3) (h a ha).smooth).continuousAt
    exact hh.tendsto.comp ((hy a ha).prodMk (continuousWithinAt_const (b := t))).tendsto
  have hk : ContinuousOn k (Icc d t) :=
    fun a ha => (h a ha).first.self_of_nhds.continuousAt.continuousWithinAt
  refine ⟨hp,?_⟩
  intro a ha
  have sub : Ioo a t ⊆ Ioo d t := Ioo_subset_Ioo ha.1 le_rfl
  have hit := (sub_integrable hi ha.1 ha.2.le le_rfl).continuousOn_mul (g := k)
    (by rw [uIcc_of_le ha.2.le]; exact hk.mono (Icc_subset_Icc ha.1 le_rfl))
  have hf := Inverse.variation_positive_iff ha.2.le
    (hp.mono (Icc_subset_Icc ha.1 le_rfl))
    ((hk.mono (sub.trans Ioo_subset_Icc_self)).mul (hc.mono sub)) hit
  apply (hf ?_).mp (by rw [he]; exact one_pos)
  intro b hb
  have hv := (h b (Ioo_subset_Icc_self (sub hb))).jet.first
  convert! hv.comp b (hd b (sub hb)) using 1
  simp only [Pi.mul_apply]
  ring


/-- Construct all one-sided traces and positivity in the upper region
from the level equations, with no separate asymptotic data for U or V. -/
theorem Upper.of_laws
    (hdt : d < t) (hy : ContinuousOn y (Icc d t)) (hz : ContinuousOn z (Icc d t))
    (hmeet : y t = z t) (hunit : peak u (y t) t = 1)
    (hchart : ∀ x ∈ Icc d t, ∀ r ∈ ({y x,z x} : Set ℝ), Chart u φ k w dw x r t)
    (ha : ∀ x ∈ Ico d t, 0 < X x t ∧ y x = X x t + φ x ∧
      Inverse.Laws X W x t (k x) (peak u (y x) t))
    (hb : ∀ x ∈ Ico d t, 0 < Y x t ∧ z x = φ x - Y x t ∧
      Inverse.Laws Y G x t (-k x) (peak u (z x) t)) :
    Upper d t (fun r => X r t) (fun r => Y r t) (fun r => W r t)
      (fun r => G r t) y z (fun r => peak u r t) := by
  have cy (a : ℝ) (h : a ∈ Icc d t) := hchart a h (y a) (by simp)
  have cz (a : ℝ) (h : a ∈ Icc d t) := hchart a h (z a) (by simp)
  have sub : Ioo d t ⊆ Ico d t := Ioo_subset_Ico_self
  have dy (a : ℝ) (h : a ∈ Ioo d t) : HasDerivAt y (-1 / X a t) a := by
    have hh := (ha a (sub h)).2.2.height.fun_add
      (cy a (Ioo_subset_Icc_self h)).profile.self_of_nhds
    rw [sub_add_cancel] at hh
    exact hh.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem h).mono
      fun b hb => (ha b (sub hb)).2.1)
  have dz (a : ℝ) (h : a ∈ Ioo d t) : HasDerivAt z (1 / Y a t) a := by
    have hh := (cz a (Ioo_subset_Icc_self h)).profile.self_of_nhds.fun_sub
      (hb a (sub h)).2.2.height
    rw [show k a - (-1 / Y a t - -k a) = 1 / Y a t by ring] at hh
    exact hh.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem h).mono
      fun b hb' => (hb b (sub hb')).2.1)
  have ia : IntervalIntegrable (fun a => -1 / X a t) volume d t := by
    have dn (a : ℝ) (h : a ∈ Ioo d t) : HasDerivAt (-y) (1 / X a t) a := by
      simpa only [neg_div,neg_neg] using (dy a h).neg
    have hi := speed_integrable (A := fun r => X r t) hdt hy.neg dn (fun a h => (ha a h).1)
    simp only [neg_div]
    exact hi.neg
  have ib := speed_integrable (A := fun r => Y r t) hdt hz dz (fun a h => (hb a h).1)
  have ca : ContinuousOn (fun a => -1 / X a t) (Ioo d t) :=
    continuousOn_const.div
      (fun a h => (ha a (sub h)).2.2.height.continuousAt.continuousWithinAt)
      (fun a h => (ha a (sub h)).1.ne')
  have cb : ContinuousOn (fun a => 1 / Y a t) (Ioo d t) :=
    continuousOn_const.div
      (fun a h => (hb a (sub h)).2.2.height.continuousAt.continuousWithinAt)
      (fun a h => (hb a (sub h)).1.ne')
  obtain ⟨cp,pp⟩ := Chart.follow cy hy dy ia ca hunit
  obtain ⟨cq,pq⟩ := Chart.follow cz hz dz ib cb (hmeet ▸ hunit)
  refine ⟨hdt,hy,hz,hmeet,hunit,cp,cq,dy,dz,
    fun a h => (ha a h).1,fun a h => (hb a h).1,?_,?_,
    fun a h => (ha a h).2.2.product,fun a h => (hb a h).2.2.product⟩
  · intro a h
    have p := pp a h
    rw [(ha a h).2.2.product] at p
    exact pos_of_mul_pos_right p (ha a h).1.le
  · intro a h
    have p := pq a h
    rw [(hb a h).2.2.product] at p
    exact pos_of_mul_pos_right p (hb a h).1.le


/-- Near an axial endpoint one may change only the height variable
(e.g. x ↦ √(2x)). The derivative of that change of coordinates need not
exist at the boundary. -/
def Patch (X : ℝ → ℝ → ℝ) (I : Set ℝ) (x t : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (Z : ℝ → ℝ → ℝ), ContinuousWithinAt g I x ∧
    ContDiffAt ℝ 3 (Function.uncurry Z) (g x,t) ∧
    ∀ᶠ a in 𝓝[I] x, X a =ᶠ[𝓝 t] Z (g a)

theorem Patch.direct {I : Set ℝ}
    (h : ContDiffAt ℝ 3 (Function.uncurry X) (x,t)) : Patch X I x t :=
  ⟨id,X,continuousWithinAt_id,h,Eventually.of_forall fun _ => EventuallyEq.rfl⟩

theorem velocity_eq {a b : ℝ} (h : X a =ᶠ[𝓝 t] Y b) :
    velocity X (peak X) a =ᶠ[𝓝 t] velocity Y (peak Y) b :=
  h.mul h.deriv

theorem Patch.traces {I : Set ℝ} (h : Patch X I x t) (hx : x ∈ I)
    (hp : 0 < X x t) (hw : 0 < peak X x t) :
    Flow.Regular (velocity X (peak X) x) t ∧
    ContinuousWithinAt (fun a => velocity X (peak X) a t) I x ∧
    ContinuousWithinAt (fun a => peak (velocity X (peak X)) a t) I x ∧
    ContinuousWithinAt (fun a => peak (peak (velocity X (peak X))) a t) I x := by
  obtain ⟨g,Z,hg,hz,he⟩ := h
  let P := velocity X (peak X)
  let Q := velocity Z (peak Z)
  have hq : ContDiffAt ℝ 2 (Function.uncurry Q) (g x,t) :=
    (hz.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mul (peak_Cn (n := 2) hz)
  have hd : ContDiffAt ℝ 1 (Function.uncurry (peak Q)) (g x,t) := peak_Cn (n := 1) hq
  have hdd := peak_Cn (n := 0) hd
  have hv : ∀ᶠ a in 𝓝[I] x, P a =ᶠ[𝓝 t] Q (g a) :=
    he.mono fun _ ha => velocity_eq ha
  have hvx := mem_of_mem_nhdsWithin hx hv
  have ht : Tendsto (fun s => (g x,s)) (𝓝 t) (𝓝 (g x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hc : Tendsto (fun a => (g a,t)) (𝓝[I] x) (𝓝 (g x,t)) :=
    (hg.prodMk (continuousWithinAt_const (b := t))).tendsto
  refine ⟨⟨mul_pos hp hw,?_,?_⟩,?_,?_,?_⟩
  · filter_upwards [ht.eventually (hq.eventually (by simp)),
      eventually_eventually_nhds.mpr hvx] with s hs hps
    exact (peak_diff hs).congr_of_eventuallyEq hps
  · have d : DifferentiableAt ℝ (peak Q (g x)) t :=
      DifferentiableAt.comp (g := Function.uncurry (peak Q)) t hd.differentiableAt_one
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (g x) t).differentiableAt
    exact d.congr_of_eventuallyEq hvx.deriv
  · have c : ContinuousWithinAt (fun a => Q (g a) t) I x := hq.continuousAt.tendsto.comp hc
    exact c.congr_of_eventuallyEq (hv.mono fun _ h => h.eq_of_nhds) hvx.eq_of_nhds
  · have c : ContinuousWithinAt (fun a => peak Q (g a) t) I x := hd.continuousAt.tendsto.comp hc
    exact c.congr_of_eventuallyEq (hv.mono fun _ h => h.deriv_eq) hvx.deriv_eq
  · have c : ContinuousWithinAt (fun a => peak (peak Q) (g a) t) I x :=
      hdd.continuousAt.tendsto.comp hc
    exact c.congr_of_eventuallyEq (hv.mono fun _ h => h.deriv.deriv_eq) hvx.deriv.deriv_eq


theorem Patch.distances {I : Set ℝ} (h : Patch X I x t) (hx : x ∈ I) :
    ContinuousWithinAt (fun a => X a t) I x ∧
    ContinuousWithinAt (fun a => peak X a t) I x := by
  obtain ⟨g,Z,hg,hz,he⟩ := h
  have hc : Tendsto (fun a => (g a,t)) (𝓝[I] x) (𝓝 (g x,t)) :=
    (hg.prodMk (continuousWithinAt_const (b := t))).tendsto
  have c₀ : ContinuousWithinAt (fun a => Z (g a) t) I x := hz.continuousAt.tendsto.comp hc
  have c₁ : ContinuousWithinAt (fun a => peak Z (g a) t) I x :=
    (peak_Cn (n := 2) hz).continuousAt.tendsto.comp hc
  have hx' := mem_of_mem_nhdsWithin hx he
  exact ⟨c₀.congr_of_eventuallyEq (he.mono fun _ h => h.eq_of_nhds) hx'.eq_of_nhds,
    c₁.congr_of_eventuallyEq (he.mono fun _ h => h.deriv_eq) hx'.deriv_eq⟩

structure Branch (l d t : ℝ) (X : ℝ → ℝ → ℝ) (k : ℝ → ℝ) : Prop where
  pos : ∀ a ∈ Icc l d, 0 < X a t
  patch : ∀ a ∈ Icc l d, Patch X (Icc l d) a t
  smooth : ∀ a ∈ Ioo l d, ContDiffAt ℝ 4 (Function.uncurry X) (a,t)
  laws : ∀ a ∈ Ioo l d, ∀ᶠ s in 𝓝 t,
    ∃ ξ, Inverse.Laws X (peak X) a s (k a) ξ

theorem Branch.positive (h : Branch l d t X k) (hp : 0 < peak X d t) :
    ∀ a ∈ Icc l d, 0 < peak X a t := by
  have hc : ContinuousOn (fun a => X a t) (Icc l d) :=
    fun a ha => ((h.patch a ha).distances ha).1
  have hu : ContinuousOn (fun a => peak X a t) (Icc l d) :=
    fun a ha => ((h.patch a ha).distances ha).2
  have hk : ContinuousOn (fun a => 1 / X a t ^ 2) (Icc l d) :=
    continuousOn_const.div (hc.pow 2) (fun a ha => pow_ne_zero _ (h.pos a ha).ne')
  intro a ha
  have sub : Icc a d ⊆ Icc l d := Icc_subset_Icc ha.1 le_rfl
  have hi : IntervalIntegrable (fun a => 1 / X a t ^ 2) volume a d :=
    (hk.mono sub).intervalIntegrable_of_Icc ha.2
  have he := Inverse.variation_positive_iff ha.2 (hu.mono sub)
    (hk.mono (Ioo_subset_Icc_self.trans sub)) hi
  apply (he ?_).mp hp
  intro b hb
  obtain ⟨ξ,hb'⟩ := (h.laws b ⟨ha.1.trans_lt hb.1,hb.2⟩).self_of_nhds
  convert! hb'.variation using 1
  ring

theorem Branch.panel (h : Branch l d t X k) (hp : 0 < peak X d t) :
    Panel l d t X (peak X) k := by
  have htr (a : ℝ) (ha : a ∈ Icc l d) :=
    (h.patch a ha).traces ha (h.pos a ha) (h.positive hp a ha)
  refine ⟨fun a ha => (htr a ha).1,fun a ha => (htr a ha).2.1,
    fun a ha => (htr a ha).2.2.1,fun a ha => (htr a ha).2.2.2,?_,?_⟩
  · intro a ha
    have hc : ContDiffAt ℝ 3 (Function.uncurry X) (a,t) := (h.smooth a ha).of_le (by norm_num)
    exact hc.mul (peak_Cn (n := 3) (h.smooth a ha))
  · intro a ha
    have hc := peak_diff ((h.smooth a ha).of_le (by norm_num))
    exact (hc.continuousAt.eventually_ne (h.pos a (Ioo_subset_Icc_self ha)).ne').and (h.laws a ha)


theorem Patch.near {I : Set ℝ} (h : Patch X I x t) (hx : x ∈ I) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (X x) s := by
  obtain ⟨g,Z,_,hz,he⟩ := h
  have ht : Tendsto (fun s => (g x,s)) (𝓝 t) (𝓝 (g x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx' := mem_of_mem_nhdsWithin hx he
  filter_upwards [ht.eventually (hz.eventually (by simp)),
    eventually_eventually_nhds.mpr hx'] with s hs hs'
  exact (peak_diff (hs.of_le (by norm_num))).congr_of_eventuallyEq hs'

theorem Matching.plus (h : Chart u φ k w dw d r t)
    (he : r = X d t + φ d)
    (hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (X d) s)
    (hu : ∀ᶠ s in 𝓝 t, u (X d s + φ d) s = d) :
    Matching u (velocity X (peak X) d) (fun s => X d s + φ d) d t r (peak X d t) := by
  have hx := Matching.of_level (p := fun s => X d s + φ d) (R := peak X d)
    h he.symm (hd.mono fun _ hs => hs.hasDerivAt.add_const _) hu
  refine ⟨hx.value,hx.speed,hx.near,hx.inverse,?_⟩
  filter_upwards [hx.eqn] with s hs
  simp only [add_sub_cancel_right] at hs
  exact hs

theorem Matching.minus (h : Chart u φ k w dw d r t)
    (he : r = φ d - Y d t)
    (hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (Y d) s)
    (hu : ∀ᶠ s in 𝓝 t, u (φ d - Y d s) s = d) :
    Matching u (velocity Y (peak Y) d) (fun s => φ d - Y d s) d t r (-peak Y d t) := by
  have hx := Matching.of_level (p := fun s => φ d - Y d s) (R := fun s => -peak Y d s)
    h he.symm (hd.mono fun _ hs => hs.hasDerivAt.const_sub _) hu
  refine ⟨hx.value,hx.speed,hx.near,hx.inverse,?_⟩
  filter_upwards [hx.eqn] with s hs
  change (φ d - Y d s - φ d) * -peak Y d s = _ at hs
  rw [show φ d - Y d s - φ d = -Y d s by ring, neg_mul_neg] at hs
  exact hs

end
end Septic.Transport
end
