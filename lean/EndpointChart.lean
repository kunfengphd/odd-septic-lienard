module
public import Inverse
public import OrbitBound

@[expose] public section
/-!
# Smooth endpoints in physical time

Take a jointly smooth family of solutions with the peak at time zero.
The determinant of the time and peak derivatives solves a scalar linear
equation along each trajectory. Its initial value is one, and it is
strictly positive also at the two axis hits. Solving x(s,t) = 0 for s
in the original time coordinate avoids differentiating the square-root
profile at zero height.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c s t l r : ℝ} {x y : ℝ → ℝ → ℝ} {I : Set ℝ}

/-- Coordinates in this section are physical time and peak height. -/
structure FamilyAt (ε a b c : ℝ) (x y : ℝ → ℝ → ℝ) (s t : ℝ) : Prop where
  xC : ContDiffAt ℝ 3 (Function.uncurry x) (s,t)
  yC : ContDiffAt ℝ 3 (Function.uncurry y) (s,t)
  ode : ∀ᶠ v in 𝓝 t, SolvesAt ε a b c (fun z => x z v) (fun z => y z v) s

def determinant (ε a b c : ℝ) (x y : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  (y s t - ε * F a b c (x s t)) * deriv (y s) t + x s t * deriv (x s) t

def divergence (ε a b c : ℝ) (x : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  -(ε * P a b c (x s t ^ 2))

theorem FamilyAt.slice (h : FamilyAt ε a b c x y s t) :
    DifferentiableAt ℝ (x s) t ∧ DifferentiableAt ℝ (y s) t := by
  have ht := (hasFDerivAt_prodMk_right (𝕜 := ℝ) s t).differentiableAt
  exact ⟨DifferentiableAt.comp (g := Function.uncurry x) t
      (h.xC.differentiableAt (by norm_num)) ht,
    DifferentiableAt.comp (g := Function.uncurry y) t
      (h.yC.differentiableAt (by norm_num)) ht⟩

/-- Derive the time derivatives of both peak derivatives from the ODE. -/
theorem FamilyAt.variation (h : FamilyAt ε a b c x y s t) :
    HasDerivAt (fun z => deriv (x z) t)
      (deriv (y s) t - ε * (P a b c (x s t ^ 2) * deriv (x s) t)) s ∧
    HasDerivAt (fun z => deriv (y z) t) (-deriv (x s) t) s := by
  have hd := h.slice
  have he : (fun v => deriv (fun z => x z v) s) =ᶠ[𝓝 t]
      fun v => y s v - ε * F a b c (x s v) := h.ode.mono fun _ hp => hp.dx.deriv
  have hf : (fun v => deriv (fun z => y z v) s) =ᶠ[𝓝 t]
      fun v => -x s v := h.ode.mono fun _ hp => hp.dy.deriv
  have hdF := (F_derivative a b c (x s t)).comp t hd.1.hasDerivAt
  have hx := (hd.2.hasDerivAt.sub (hdF.const_mul ε)).congr_of_eventuallyEq he
  have hy := hd.1.hasDerivAt.neg.congr_of_eventuallyEq hf
  rw [← hx.deriv, ← hy.deriv]
  exact ⟨Inverse.mixed_partial (h.xC.of_le (by norm_num)),
    Inverse.mixed_partial (h.yC.of_le (by norm_num))⟩

/-- Liouville's equation in the time and peak coordinates. -/
theorem FamilyAt.liouville (h : FamilyAt ε a b c x y s t) :
    HasDerivAt (determinant ε a b c x y t)
      (divergence ε a b c x t s * determinant ε a b c x y t s) s := by
  have hsol := h.ode.self_of_nhds
  have hvar := h.variation
  have hF := (F_derivative a b c (x s t)).comp s hsol.dx
  have hvel := hsol.dy.sub (hF.const_mul ε)
  convert! (hvel.mul hvar.2).add (hsol.dx.mul hvar.1) using 1
  simp only [divergence, determinant, Pi.sub_apply, Function.comp_apply]
  ring

/-- Normalization uses only stationarity and the prescribed peak height. -/
theorem FamilyAt.at_peak (h : FamilyAt ε a b c x y 0 t)
    (h₁ : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v)
    (h₂ : y 0 t = ε * F a b c (x 0 t)) :
    determinant ε a b c x y t 0 = 1 := by
  have hx := h.slice.1.hasDerivAt
  have hi : (fun v => x 0 v * x 0 v / 2) =ᶠ[𝓝 t] id := by
    filter_upwards [h₁] with v hv
    simpa only [sq, id] using hv
  have eq := ((hx.fun_mul hx).div_const 2).unique ((hasDerivAt_id t).congr_of_eventuallyEq hi)
  unfold determinant
  rw [h₂, sub_self, zero_mul, zero_add]
  nlinarith only [eq]

theorem det_transport (hlr : l ≤ r)
    (h : ∀ s ∈ Icc l r, FamilyAt ε a b c x y s t) :
    determinant ε a b c x y t r =
      determinant ε a b c x y t l * Real.exp (∫ s in l..r, divergence ε a b c x t s) := by
  have hc : ContinuousOn (divergence ε a b c x t) (Icc l r) := by
    have hx : ContinuousOn (fun s => x s t) (Icc l r) :=
      fun s hs => (h s hs).ode.self_of_nhds.dx.continuousAt.continuousWithinAt
    unfold divergence P
    fun_prop
  exact Inverse.variation_transport hlr
    (fun s hs => (h s hs).liouville.continuousAt.continuousWithinAt)
    (hc.mono Ioo_subset_Icc_self) (hc.intervalIntegrable_of_Icc hlr)
    (fun s hs => (h s (Ioo_subset_Icc_self hs)).liouville)

theorem det_value (h : ∀ z ∈ uIcc 0 s, FamilyAt ε a b c x y z t)
    (h₁ : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v)
    (h₂ : y 0 t = ε * F a b c (x 0 t)) :
    determinant ε a b c x y t s = Real.exp (∫ z in (0 : ℝ)..s, divergence ε a b c x t z) := by
  have he := (h 0 left_mem_uIcc).at_peak h₁ h₂
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at h
    rw [det_transport hs h, he, one_mul]
  · rw [uIcc_of_ge hs] at h
    have H := det_transport hs h
    rw [he, intervalIntegral.integral_symm, Real.exp_neg, ← div_eq_mul_inv] at H
    exact ((div_eq_iff (Real.exp_pos _).ne').mp H.symm).trans (one_mul _)


/-- The actual axial crossing time is a C³ function of peak height.
Time is solved in the polynomial system, so height zero is harmless. -/
theorem FamilyAt.solve_time (h : FamilyAt ε a b c x y s t)
    (hx : x s t = 0) (hy : y s t ≠ 0) :
    ∃ τ : ℝ → ℝ, τ t = s ∧ ContDiffAt ℝ 3 τ t ∧
      (∀ᶠ v in 𝓝 t, x (τ v) v = 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s,t), x z.1 z.2 = 0 ↔ τ z.2 = z.1 := by
  let f : ℝ → ℝ := fun _ => y s t + s
  have hd : HasDerivAt (fun r => x r t) (f 0 - s) s := by
    simpa [hx, F, f] using h.ode.self_of_nhds.dx
  obtain ⟨T, ht, hT, hs, hU⟩ := Inverse.exists_branch (by norm_num) h.xC hx hd
    (show f 0 - s ≠ 0 by simpa [f] using hy)
  have hp : ContDiffAt ℝ 3 (fun v : ℝ => ((0:ℝ),v)) t := by fun_prop
  refine ⟨T 0, ht, ContDiffAt.comp (g := Function.uncurry T) t hT hp,
    hp.continuousAt.tendsto.eventually hs, ?_⟩
  have hst : ContinuousAt (fun z : ℝ × ℝ => (((0:ℝ),z.2),z.1)) (s,t) := by fun_prop
  exact hst.tendsto.eventually hU

/-- The transversal contribution vanishes because y_s = 0 on the axis. -/
theorem FamilyAt.axial_velocity (h : FamilyAt ε a b c x y s t)
    {τ : ℝ → ℝ} (hτ : τ t = s) (hd : DifferentiableAt ℝ τ t) (hx : x s t = 0) :
    HasDerivAt (fun v => y (τ v) v) (deriv (y s) t) t := by
  let D := fderiv ℝ (Function.uncurry y) (s,t)
  have hD := (h.yC.differentiableAt (by norm_num)).hasFDerivAt
  have h₁ : HasDerivAt (fun r => y r t) (D (1,0)) s :=
    hD.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)) rfl
  have h₂ : HasDerivAt (y s) (D (0,1)) t :=
    hD.comp_hasDerivAt_of_eq t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) rfl
  have h₃ : HasDerivAt (fun v => y (τ v) v) (D (deriv τ t,1)) t :=
    hD.comp_hasDerivAt_of_eq t (hd.hasDerivAt.prodMk (hasDerivAt_id' t)) (by simp [hτ])
  have hz := h₁.unique h.ode.self_of_nhds.dy
  have hsplit : (deriv τ t, (1 : ℝ)) = (0,1) + deriv τ t • ((1,0) : ℝ × ℝ) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, hz, hx, neg_zero, mul_zero, add_zero,
    ← h₂.deriv] at h₃
  exact h₃

theorem regular_of_c3 {A : ℝ → ℝ} (h : ContDiffAt ℝ 3 A t) : ReturnMap.Regular A t := by
  have h₁ : ContDiffAt ℝ 2 (deriv A) t := h.derivWithin (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (deriv (deriv A)) t := h₁.derivWithin (by norm_num)
  exact ⟨(h.eventually (by simp)).mono fun _ hs => hs.differentiableAt (by norm_num),
    (h₁.eventually (by simp)).mono fun _ hs => hs.differentiableAt (by norm_num),
    h₂.differentiableAt_one⟩

/-- For any continuous selection of hitting times, the signed endpoint
is C³ and its squared distance divided by two has strictly positive
derivative. No derivatives of the hitting time enter the formula. -/
theorem axis_product {τ : ℝ → ℝ}
    (h : ∀ z ∈ uIcc 0 (τ t), FamilyAt ε a b c x y z t)
    (h₁ : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v)
    (h₂ : y 0 t = ε * F a b c (x 0 t))
    (hc : ContinuousAt τ t) (hx : ∀ᶠ v in 𝓝 t, x (τ v) v = 0)
    (hy : y (τ t) t ≠ 0) :
    ContDiffAt ℝ 3 (fun v => y (τ v) v) t ∧
      y (τ t) t * deriv (fun v => y (τ v) v) t =
        Real.exp (∫ z in (0 : ℝ)..τ t, divergence ε a b c x t z) := by
  have h0 := h (τ t) right_mem_uIcc
  have hz := hx.self_of_nhds
  obtain ⟨T, _, hT, _, he⟩ := h0.solve_time hz hy
  have ht : ContDiffAt ℝ 3 τ t := by
    apply hT.congr_of_eventuallyEq
    have hp : Tendsto (fun v => (τ v,v)) (𝓝 t) (𝓝 (τ t,t)) :=
      (hc.prodMk continuousAt_id).tendsto
    filter_upwards [hp.eventually he, hx] with v hv hxv
    exact (hv.mp hxv).symm
  constructor
  · exact ContDiffAt.comp (g := Function.uncurry y) (f := fun v => (τ v,v))
      t h0.yC (ht.prodMk contDiffAt_id)
  · rw [(h0.axial_velocity rfl (ht.differentiableAt (by norm_num)) hz).deriv,
      ← det_value h h₁ h₂]
    simp [determinant, hz, F]

/-- A transverse hit has a C³ local continuation, even when no selection
of endpoint times is supplied. -/
theorem exists_axial_distance
    (h : ∀ z ∈ uIcc 0 s, FamilyAt ε a b c x y z t)
    (h₁ : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v)
    (h₂ : y 0 t = ε * F a b c (x 0 t))
    (hx : x s t = 0) (hy : y s t ≠ 0) :
    ∃ τ : ℝ → ℝ, τ t = s ∧ ContDiffAt ℝ 3 τ t ∧
      (∀ᶠ v in 𝓝 t, x (τ v) v = 0) ∧
      ContDiffAt ℝ 3 (fun v => y (τ v) v) t ∧
      0 < y s t * deriv (fun v => y (τ v) v) t := by
  obtain ⟨T, hT, hC, hx', _⟩ := (h s right_mem_uIcc).solve_time hx hy
  have h' : ∀ z ∈ uIcc 0 (T t), FamilyAt ε a b c x y z t := by rwa [hT]
  have hY : y (T t) t ≠ 0 := by rwa [hT]
  obtain ⟨hc, hp⟩ := axis_product h' h₁ h₂ hC.continuousAt hx' hY
  exact ⟨T, hT, hC, hx', hc, by rw [← hT, hp]; exact Real.exp_pos _⟩


/-- One side of a right arc, parametrized from the peak to the first hit.
No regularity or even continuity in the hitting time is assumed. -/
structure Shot (ε a b c : ℝ) (x y : ℝ → ℝ → ℝ) (s t : ℝ) : Prop where
  family : ∀ z ∈ uIcc 0 s, FamilyAt ε a b c x y z t
  peak : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v
  turn : y 0 t = ε * F a b c (x 0 t)
  hit : x s t = 0
  positive : ∀ w ∈ Ico (0 : ℝ) 1, 0 < x (w * s) t

theorem Shot.transverse (h : Shot ε a b c x y s t) : y s t ≠ 0 := by
  have hd := det_value h.family h.peak h.turn
  intro he
  have hp : 0 < determinant ε a b c x y t s := hd.symm ▸ Real.exp_pos _
  simp [determinant, h.hit, he, F] at hp

theorem Shot.sign (h : Shot ε a b c x y s t) : y s t * s < 0 := by
  have hn : s ≠ 0 := by
    intro he
    have hp := h.positive 0 (left_mem_Ico.mpr one_pos)
    have hz := h.hit
    simp [he] at hz hp
    exact hp.ne' hz
  have hv : HasDerivAt (fun z => x z t) (y s t) s := by
    simpa [h.hit, F] using (h.family s right_mem_uIcc).ode.self_of_nhds.dx
  have hd : HasDerivAt (fun w => x (w * s) t) (y s t * s) 1 := by
    have hw : HasDerivAt (fun w => w * s) s 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const s
    exact hv.comp_of_eq 1 hw (one_mul s).symm
  apply lt_of_not_ge
  intro hge
  have hp : 0 < deriv (fun w => x (w * s) t) 1 := by
    rw [hd.deriv]
    exact hge.lt_of_ne (mul_ne_zero h.transverse hn).symm
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hp (by simpa using h.hit)
  have hh : ∀ᶠ w in 𝓝[<] (1 : ℝ), x (w * s) t < 0 := by
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with w hw (hz : w < 1)
    rw [← sign_eq_neg_one_iff, hw, sign_eq_neg_one_iff]
    exact sub_neg.mpr hz
  obtain ⟨w, hw, hv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT one_pos)).and hh).exists
  exact hv.not_ge (h.positive w ⟨hw.1.le, hw.2⟩).le

/-- Compactness prevents a nearer zero from appearing on a continued
time segment. The endpoint is treated by local uniqueness, the rest by
strict positivity. -/
theorem Shot.no_earlier {T : ℝ → ℝ} (h : Shot ε a b c x y s t)
    (hT : T t = s) (hc : ContinuousAt T t)
    (hu : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,t), x z.1 z.2 = 0 ↔ T z.2 = z.1) :
    ∀ᶠ v in 𝓝 t, ∀ w ∈ Icc (0 : ℝ) 1, x (w * T v) v = 0 → T v = w * T v := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro w hw
  have hp : Tendsto (fun z : ℝ × ℝ => (z.2 * T z.1,z.1)) (𝓝 (t,w)) (𝓝 (w*s,t)) := by
    rw [← hT]
    exact ((continuousAt_snd.mul (hc.comp continuousAt_fst)).prodMk continuousAt_fst).tendsto
  rcases hw.2.eq_or_lt with he | hl
  · subst w
    rw [one_mul] at hp
    exact (hp.eventually hu).mono fun _ hz => hz.mp
  · have hmem : w * s ∈ uIcc 0 s := by
      rcases le_total 0 s with hs | hs
      · rw [uIcc_of_le hs]
        exact ⟨mul_nonneg hw.1 hs, mul_le_of_le_one_left hs hl.le⟩
      · rw [uIcc_of_ge hs]
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hw.1 hs⟩
    have he := (h.family (w*s) hmem).xC.continuousAt.eventually_ne
      (show Function.uncurry x (w*s,t) ≠ 0 from (h.positive w ⟨hw.1,hl⟩).ne')
    exact (hp.eventually he).mono fun _ hz hzero => (hz hzero).elim


/-- A first hit on a specified side necessarily agrees with its local
implicit continuation. -/
theorem Shot.time_c3 {τ : ℝ → ℝ}
    (h : ∀ᶠ v in 𝓝 t, Shot ε a b c x y (τ v) v)
    (hside : ∀ᶠ v in 𝓝 t, 0 < τ t * τ v) : ContDiffAt ℝ 3 τ t := by
  have h0 := h.self_of_nhds
  obtain ⟨T, ht, hC, hz, he⟩ :=
    (h0.family (τ t) right_mem_uIcc).solve_time h0.hit h0.transverse
  have hT : ∀ᶠ v in 𝓝 t, 0 < τ t * T v :=
    (continuousAt_const.mul hC.continuousAt).eventually
      (eventually_gt_nhds (by simp only [Pi.mul_apply,ht]; exact hside.self_of_nhds))
  apply hC.congr_of_eventuallyEq
  filter_upwards [h, hside, hT, hz, h0.no_earlier ht hC.continuousAt he]
    with v hv hv' hp hx hu
  have hd : 0 < τ v / T v := by
    rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]
    exact div_pos hv' hp
  rcases le_or_gt (τ v / T v) 1 with hlo | hhi
  · have ht' : τ v / T v * T v = τ v := div_mul_cancel₀ _ (right_ne_zero_of_mul hp.ne')
    exact ((hu (τ v / T v) ⟨hd.le,hlo⟩ (by rw [ht', hv.hit])).trans ht').symm
  · have hw : T v / τ v ∈ Ico (0:ℝ) 1 := by
      rw [← inv_div]
      exact ⟨(inv_pos.mpr hd).le, inv_lt_one_of_one_lt₀ hhi⟩
    have hpos := hv.positive _ hw
    rw [div_mul_cancel₀ _ (right_ne_zero_of_mul hv'.ne'), hx] at hpos
    exact hpos.false.elim

theorem Shot.endpoint {τ : ℝ → ℝ}
    (h : ∀ᶠ v in 𝓝 t, Shot ε a b c x y (τ v) v)
    (hside : ∀ᶠ v in 𝓝 t, 0 < τ t * τ v) :
    ContDiffAt ℝ 3 (fun v => y (τ v) v) t ∧
      0 < y (τ t) t * deriv (fun v => y (τ v) v) t := by
  have h0 := h.self_of_nhds
  have hc := (Shot.time_c3 h hside).continuousAt
  obtain ⟨hs,hd⟩ := axis_product h0.family h0.peak h0.turn hc (h.mono fun _ hv => hv.hit)
    h0.transverse
  exact ⟨hs,hd.symm ▸ Real.exp_pos _⟩


variable {L R : ℝ → ℝ}

/-- A physical solution family along the complete right segment.
The raw times L and R are only required to delimit the positive
excursion. Their smoothness and the signs of both hits are consequences. -/
structure Tube (ε a b c : ℝ) (x y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (t : ℝ) : Prop where
  left : L t < 0
  right : 0 < R t
  family : ∀ z ∈ Icc (L t) (R t), FamilyAt ε a b c x y z t
  peak : x 0 t ^ 2 / 2 = t
  turn : y 0 t = ε * F a b c (x 0 t)
  start : x (L t) t = 0
  finish : x (R t) t = 0
  positive : ∀ z ∈ Ioo (L t) (R t), 0 < x z t

def upper (y : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) := y (L t) t
def lower (y : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (t : ℝ) := -y (R t) t

theorem Tube.right_arc (h : Tube ε a b c x y L R t) :
    Right ε a b c (upper y L t) (lower y R t) := by
  exact ⟨fun s => x s t, fun s => y s t, L t, R t, h.left.trans h.right,
    fun s hs => (h.family s hs).ode.self_of_nhds, h.start, rfl, h.finish,
    (neg_neg _).symm, h.positive⟩

theorem Tube.shots (h : Tube ε a b c x y L R t)
    (hp : ∀ᶠ v in 𝓝 t, x 0 v ^ 2 / 2 = v) :
    Shot ε a b c x y (L t) t ∧ Shot ε a b c x y (R t) t := by
  refine ⟨⟨?_, hp, h.turn, h.start, ?_⟩, ⟨?_, hp, h.turn, h.finish, ?_⟩⟩
  · rw [uIcc_of_ge h.left.le]
    exact fun z hz => h.family z ⟨hz.1, hz.2.trans h.right.le⟩
  · intro w hw
    refine h.positive _ ⟨?_, (mul_nonpos_of_nonneg_of_nonpos hw.1 h.left.le).trans_lt h.right⟩
    exact (one_mul _).symm.trans_lt (mul_lt_mul_of_neg_right hw.2 h.left)
  · rw [uIcc_of_le h.right.le]
    exact fun z hz => h.family z ⟨h.left.le.trans hz.1, hz.2⟩
  · intro w hw
    exact h.positive _ ⟨h.left.trans_le (mul_nonneg hw.1 h.right.le),
      (mul_lt_mul_of_pos_right hw.2 h.right).trans_eq (one_mul _)⟩

theorem distances_at (h : ∀ᶠ v in 𝓝 t, Tube ε a b c x y L R v) :
    ContDiffAt ℝ 3 (upper y L) t ∧ 0 < upper y L t ∧ 0 < deriv (upper y L) t ∧
    ContDiffAt ℝ 3 (lower y R) t ∧ 0 < lower y R t ∧ 0 < deriv (lower y R) t := by
  have hp := h.mono fun _ hv => hv.peak
  have hn := (h.and (eventually_eventually_nhds.mpr hp)).mono fun _ hv =>
    hv.1.shots hv.2
  have hL := hn.mono fun _ hv => hv.1
  have hR := hn.mono fun _ hv => hv.2
  have hl := h.self_of_nhds.left
  have hr := h.self_of_nhds.right
  obtain ⟨hu, hdu⟩ := Shot.endpoint hL (h.mono fun _ hv => mul_pos_of_neg_of_neg hl hv.left)
  obtain ⟨hv, hdv⟩ := Shot.endpoint hR (h.mono fun _ hw => mul_pos hr hw.right)
  have hua : 0 < y (L t) t := pos_of_mul_neg_left hL.self_of_nhds.sign hl.le
  have hva : y (R t) t < 0 := neg_of_mul_neg_left hR.self_of_nhds.sign hr.le
  refine ⟨hu, hua, pos_of_mul_pos_right hdu hua.le, hv.neg, neg_pos.mpr hva, ?_⟩
  have he : 0 < (-y (R t) t) * (-deriv (fun v => y (R v) v) t) := by
    rwa [neg_mul_neg]
  have hh := (hv.differentiableAt (by norm_num)).hasDerivAt.neg
  exact hh.deriv.symm ▸ pos_of_mul_pos_right he (neg_pos.mpr hva).le

theorem distances (ho : IsOpen I) (h : ∀ t ∈ I, Tube ε a b c x y L R t) :
    Section.Ends I (upper y L) ∧ Section.Ends I (lower y R) := by
  have he t (ht : t ∈ I) := distances_at ((ho.eventually_mem ht).mono h)
  exact ⟨⟨fun t ht => regular_of_c3 (he t ht).1, fun t ht => (he t ht).2.1,
      fun t ht => (he t ht).2.2.1⟩,
    ⟨fun t ht => regular_of_c3 (he t ht).2.2.2.1, fun t ht => (he t ht).2.2.2.2.1,
      fun t ht => (he t ht).2.2.2.2.2⟩⟩

theorem chart_of_tubes (hi : I.OrdConnected) (ho : IsOpen I)
    (h : ∀ t ∈ I, Tube ε a b c x y L R t)
    (cover : ∀ u v, Right ε a b c u v → ∃ t ∈ I, upper y L t = u ∧ lower y R t = v) :
    Chart ε a b c I (upper y L) (lower y R) := by
  obtain ⟨hu,hv⟩ := distances ho h
  refine ⟨hi,ho,hu,hv,fun u v => ⟨cover u v, ?_⟩⟩
  rintro ⟨t,ht,rfl,rfl⟩
  exact (h t ht).right_arc

end
end Septic.Axis
end
