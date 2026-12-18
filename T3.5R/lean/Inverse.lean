module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Local inverse branches of a transverse half-orbit

The source coordinates of u are (ordinate, peak). The corresponding
coordinates of Y are (height, peak). The implicit equation is solved in
both parameters at once. Smoothness here is local, at a regular point of
the two-parameter family. No continuation to the peak is assumed.
-/

@[expose] public section
open Filter
open scoped Topology ContDiff

namespace Septic.Inverse
noncomputable section

variable {u Y : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {y h t k : ℝ} {n : ℕ∞ω}

def Solves (u Y : ℝ → ℝ → ℝ) (h t : ℝ) : Prop :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (h,t), u (Y z.1 z.2) z.2 = z.1

/-- The transverse ordinate yields a locally unique inverse branch with
the same joint differentiability class as u. -/
theorem exists_branch (hn : n ≠ 0)
    (hu : ContDiffAt ℝ n (Function.uncurry u) (y,t)) (hp : u y t = h)
    (hdy : HasDerivAt (fun r => u r t) (φ h - y) y) (hne : φ h - y ≠ 0) :
    ∃ Y : ℝ → ℝ → ℝ, Y h t = y ∧ ContDiffAt ℝ n (Function.uncurry Y) (h,t) ∧
      Solves u Y h t ∧
      ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((h,t),y), u z.2 z.1.2 = z.1.1 ↔ Y z.1.1 z.1.2 = z.2 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => u z.2 z.1.2 - z.1.1
  let p : (ℝ × ℝ) × ℝ := ((h,t),y)
  have hargs : ContDiffAt ℝ n (fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2)) p := by fun_prop
  have hF : ContDiffAt ℝ n F p :=
    (ContDiffAt.comp (g := Function.uncurry u) p hu hargs).sub (show ContDiffAt ℝ n (fun z : (ℝ × ℝ) × ℝ => z.1.1) p by fun_prop)
  have hslice : HasFDerivAt (fun r => u r t - h)
      (fderiv ℝ F p ∘L .inr ℝ (ℝ × ℝ) ℝ) y :=
    HasFDerivAt.comp (g := F) y (hF.differentiableAt hn).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (h,t) y)
  have hi : (fderiv ℝ F p ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hslice.unique ((hdy.sub_const h).hasFDerivAt_equiv hne)]
    exact ContinuousLinearMap.isInvertible_equiv
  let g := hF.implicitFunction hn hi
  refine ⟨fun r s => g (r,s), hF.implicitFunction_apply_self hn hi,
    hF.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction hn hi] with z hz
    change u (g z) z.2 - z.1 = u y t - h at hz
    rw [hp, sub_self] at hz
    exact sub_eq_zero.mp hz
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction hn hi] with z hz
    change u z.2 z.1.2 - z.1.1 = u y t - h ↔ g z.1 = z.2 at hz
    rw [hp, sub_self, sub_eq_zero] at hz
    exact hz

/-- Any continuous local choice of the same inverse agrees with the
implicit branch near the base point. -/
theorem branch_smooth (hn : n ≠ 0)
    (hu : ContDiffAt ℝ n (Function.uncurry u) (Y h t,t))
    (hdy : HasDerivAt (fun r => u r t) (φ h - Y h t) (Y h t))
    (hne : φ h - Y h t ≠ 0) (hs : Solves u Y h t)
    (hc : ContinuousAt (Function.uncurry Y) (h,t)) :
    ContDiffAt ℝ n (Function.uncurry Y) (h,t) := by
  obtain ⟨Z, _, hz, _, he⟩ := exists_branch hn hu hs.self_of_nhds hdy hne
  apply hz.congr_of_eventuallyEq
  have ht : Tendsto (fun z : ℝ × ℝ => (z,Y z.1 z.2)) (𝓝 (h,t)) (𝓝 ((h,t),Y h t)) :=
    (continuousAt_id.prodMk hc).tendsto
  filter_upwards [ht.eventually he, hs] with z heq hsol
  exact (heq.mp hsol).symm

/-- One-dimensional inversion in the height variable needs only continuity
of the chosen branch, with no differentiability assumption on that branch. -/
theorem height_derivative
    (hs : Solves u Y h t) (hc : ContinuousAt (fun x => Y x t) h)
    (hdy : HasDerivAt (fun r => u r t) (φ h - Y h t) (Y h t))
    (hne : φ h - Y h t ≠ 0) :
    HasDerivAt (fun x => Y x t) ((φ h - Y h t)⁻¹) h := by
  apply HasDerivAt.of_local_left_inverse hc hdy hne
  have ht : Tendsto (fun x => (x,t)) (𝓝 h) (𝓝 (h,t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  exact ht.eventually hs

/-- Implicit derivative in the peak variable, keeping the height fixed.
The formula is signed, so it applies to both ordinates. -/
theorem peak_product (hs : Solves u Y h t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (Y h t,t))
    (hy : DifferentiableAt ℝ (Y h) t)
    (hdy : HasDerivAt (fun r => u r t) (φ h - Y h t) (Y h t)) :
    deriv (u (Y h t)) t = (Y h t - φ h) * deriv (Y h) t := by
  let D := fderiv ℝ (Function.uncurry u) (Y h t,t)
  have h₁ : HasDerivAt (fun r => u r t) (D (1,0)) (Y h t) :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq (Y h t)
      ((hasDerivAt_id' (Y h t)).prodMk (hasDerivAt_const (Y h t) t)) rfl
  have h₂ : HasDerivAt (u (Y h t)) (D (0,1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t (Y h t)).prodMk (hasDerivAt_id' t)) rfl
  have h₃ : HasDerivAt (fun s => u (Y h s) s) (D (deriv (Y h) t,1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq t (hy.hasDerivAt.prodMk (hasDerivAt_id' t)) rfl
  have ht : Tendsto (fun s => (h,s)) (𝓝 t) (𝓝 (h,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have he : (fun s => u (Y h s) s) =ᶠ[𝓝 t] fun _ => h := ht.eventually hs
  have hz := h₃.unique ((hasDerivAt_const t h).congr_of_eventuallyEq he)
  have hsplit : (deriv (Y h) t, (1 : ℝ)) = (0,1) + deriv (Y h) t • ((1,0) : ℝ × ℝ) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, h₁.unique hdy, ← h₂.deriv] at hz
  linarith only [hz]

/-- Signed distance from the profile and signed ordinate velocity. -/
def gap (φ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (h t : ℝ) := Y h t - φ h

def speed (Y : ℝ → ℝ → ℝ) (h t : ℝ) := deriv (Y h) t

/-- Simultaneous forms of (3) and (4), with k replaced by -k on the lower branch. -/
structure Laws (A U : ℝ → ℝ → ℝ) (h t k ξ : ℝ) : Prop where
  peak : HasDerivAt (A h) (U h t) t
  height : HasDerivAt (fun x => A x t) (-1 / A h t - k) h
  variation : HasDerivAt (fun x => U x t) (U h t / A h t ^ 2) h
  product : ξ = A h t * U h t

/-- The identity ξ = (Y - φ)Y_t holds throughout a neighborhood in height. -/
theorem peak_product_near (hs : Solves u Y h t)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (Y h t,t))
    (hy : ContDiffAt ℝ 1 (Function.uncurry Y) (h,t))
    (hode : ∀ᶠ r in 𝓝 (Y h t), HasDerivAt (fun z => u z t) (φ (u r t) - r) r) :
    ∀ᶠ x in 𝓝 h, deriv (u (Y x t)) t = gap φ Y x t * speed Y x t := by
  have ht : Tendsto (fun x => (x,t)) (𝓝 h) (𝓝 (h,t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hyc : ContinuousAt (fun x => Y x t) h := hy.continuousAt.tendsto.comp ht
  have hyt : Tendsto (fun x => (Y x t,t)) (𝓝 h) (𝓝 (Y h t,t)) :=
    (hyc.prodMk continuousAt_const).tendsto
  have he : ∀ᶠ x in 𝓝 h, Solves u Y x t := ht.eventually (eventually_eventually_nhds.mpr hs)
  filter_upwards [he, ht.eventually (hy.eventually (by simp)),
    hyt.eventually (hu.eventually (by simp)), hyc.tendsto.eventually hode] with x hx hY hU hD
  have heq : u (Y x t) t = x := hx.self_of_nhds
  rw [heq] at hD
  have hd : DifferentiableAt ℝ (Y x) t :=
    DifferentiableAt.comp (g := Function.uncurry Y) t hY.differentiableAt_one
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).differentiableAt
  exact peak_product hx hU.differentiableAt_one hd hD

/-- Height differentiation of the signed velocity via ξ/(Y-φ).
Only the first ordinate variation of u is needed. -/
theorem signed_laws (hs : Solves u Y h t)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (Y h t,t))
    (hc : ContinuousAt (Function.uncurry Y) (h,t))
    (hode : ∀ᶠ r in 𝓝 (Y h t), HasDerivAt (fun z => u z t) (φ (u r t) - r) r)
    (hne : φ h - Y h t ≠ 0) (hφ : HasDerivAt φ k h)
    (hξ : HasDerivAt (fun r => deriv (u r) t) (k * deriv (u (Y h t)) t) (Y h t)) :
    Laws (gap φ Y) (speed Y) h t k (deriv (u (Y h t)) t) := by
  have hdy := hode.self_of_nhds
  rw [show u (Y h t) t = h from hs.self_of_nhds] at hdy
  have hy := branch_smooth one_ne_zero hu hdy hne hs hc
  have hyc : ContinuousAt (fun x => Y x t) h :=
    hc.tendsto.comp (continuousAt_id.prodMk continuousAt_const).tendsto
  have hyp : DifferentiableAt ℝ (Y h) t :=
    DifferentiableAt.comp (g := Function.uncurry Y) t hy.differentiableAt_one
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) h t).differentiableAt
  have hd := height_derivative hs hyc hdy hne
  have hA : HasDerivAt (fun x => gap φ Y x t) (-1 / gap φ Y h t - k) h := by
    convert! hd.sub hφ using 1
    unfold gap
    rw [← neg_sub (φ h) (Y h t), neg_div_neg_eq, one_div]
  have ha : gap φ Y h t ≠ 0 := by
    unfold gap
    rw [← neg_sub (φ h) (Y h t)]
    exact neg_ne_zero.mpr hne
  have hprod := peak_product_near hs hu hy hode
  have heq := hprod.self_of_nhds
  refine ⟨hyp.hasDerivAt.sub_const (φ h), hA, ?_, heq⟩
  have he : (fun x => speed Y x t) =ᶠ[𝓝 h]
      (fun x => deriv (u (Y x t)) t / gap φ Y x t) := by
    filter_upwards [hprod, hA.continuousAt.eventually_ne ha] with x hx hax
    rw [hx, mul_div_cancel_left₀ _ hax]
  have hquot := ((hξ.comp h hd).fun_div hA ha).congr_of_eventuallyEq he
  convert! hquot using 1
  simp only [Function.comp_apply, heq]
  rw [show φ h - Y h t = -gap φ Y h t by unfold gap; ring]
  field_simp
  ring

variable {A B U V : ℝ → ℝ → ℝ} {ξ η : ℝ}

/-- The lower distance is the negative signed distance. -/
theorem Laws.neg (H : Laws A U h t k ξ) :
    Laws (fun x r => -A x r) (fun x r => -U x r) h t (-k) ξ := by
  refine ⟨H.peak.neg, ?_, ?_, ?_⟩
  · convert! H.height.neg using 1
    rw [div_neg]
    ring
  · convert! H.variation.neg using 1
    rw [neg_sq, neg_div]
  · rw [neg_mul_neg]
    exact H.product

theorem Laws.positive (H : Laws A U h t k ξ) (ha : 0 < A h t) (hx : 0 < ξ) :
    0 < U h t := by
  rw [H.product] at hx
  exact pos_of_mul_pos_right hx ha.le

/-- Product transport. It gives (AU)_h = -kU and (BV)_h = kV. -/
theorem Laws.product_derivative (H : Laws A U h t k ξ) (ha : A h t ≠ 0) :
    HasDerivAt (fun x => A x t * U x t) (-k * U h t) h := by
  convert! H.height.mul H.variation using 1
  field_simp
  ring

/-- The t-derivative of X = A²/2 is the ordinate variation itself. -/
theorem Laws.square_derivative (H : Laws A U h t k ξ) :
    HasDerivAt (fun r => A h r ^ 2 / 2) ξ t := by
  simp_rw [sq]
  convert! (H.peak.mul H.peak).div_const 2 using 1
  rw [H.product]
  ring

theorem displacement_derivative (H : Laws A U h t k ξ) (K : Laws B V h t (-k) η) :
    HasDerivAt (fun r => A h r ^ 2 / 2 - B h r ^ 2 / 2) (ξ - η) t :=
  H.square_derivative.sub K.square_derivative

/-- Local derivative of J used in the strict cost comparison. -/
theorem J_derivative (H : Laws A U h t k ξ) (K : Laws B V h t (-k) η)
    (ha : A h t ≠ 0) (hb : B h t ≠ 0) :
    HasDerivAt (fun x => A x t * U x t ^ 2 + B x t * V x t ^ 2)
      ((1 / A h t - k) * U h t ^ 2 + (1 / B h t + k) * V h t ^ 2) h := by
  simp_rw [sq]
  convert! (H.height.mul (H.variation.mul H.variation)).add
    (K.height.mul (K.variation.mul K.variation)) using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Exchange the two ordinary partial derivatives using the symmetry of
the second Fréchet derivative. Both sides are actual derivatives in one variable. -/
theorem mixed_partial (hu : ContDiffAt ℝ 2 (Function.uncurry u) (y,t)) :
    HasDerivAt (fun r => deriv (u r) t)
      (deriv (fun s => deriv (fun r => u r s) y) t) y := by
  let D := fderiv ℝ (Function.uncurry u)
  let E := fderiv ℝ D (y,t)
  have hd : DifferentiableAt ℝ D (y,t) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ht : Tendsto (fun s => (y,s)) (𝓝 t) (𝓝 (y,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hy : Tendsto (fun r => (r,t)) (𝓝 y) (𝓝 (y,t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd₁ : HasDerivAt (fun s => D (y,s)) (E (0,1)) t :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t)) rfl
  have hd₂ : HasDerivAt (fun r => D (r,t)) (E (1,0)) y :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t)) rfl
  have H₁ : HasDerivAt (fun s => D (y,s) (1,0)) (E (0,1) (1,0)) t := by
    simpa only [map_zero, add_zero] using hd₁.clm_apply (hasDerivAt_const t ((1,0) : ℝ × ℝ))
  have H₂ : HasDerivAt (fun r => D (r,t) (0,1)) (E (1,0) (0,1)) y := by
    simpa only [map_zero, add_zero] using hd₂.clm_apply (hasDerivAt_const y ((0,1) : ℝ × ℝ))
  have he₁ : (fun s => deriv (fun r => u r s) y) =ᶠ[𝓝 t] fun s => D (y,s) (1,0) := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with s hs
    have hh : HasDerivAt (fun r => u r s) (D (y,s) (1,0)) y :=
      (hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq y
        ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s)) rfl
    exact hh.deriv
  have he₂ : (fun r => deriv (u r) t) =ᶠ[𝓝 y] fun r => D (r,t) (0,1) := by
    filter_upwards [hy.eventually (hu.eventually (by simp))] with r hr
    have hh : HasDerivAt (u r) (D (r,t) (0,1)) t :=
      (hr.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t)) rfl
    exact hh.deriv
  have hsymm : E (0,1) (1,0) = E (1,0) (0,1) :=
    hu.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  rw [(H₁.congr_of_eventuallyEq he₁).deriv, hsymm]
  exact H₂.congr_of_eventuallyEq he₂

/-- Differentiate the ordinate equation in the peak parameter. -/
theorem first_variation (hu : ContDiffAt ℝ 2 (Function.uncurry u) (y,t))
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => u r s) (φ (u y s) - y) y)
    (hφ : HasDerivAt φ k (u y t)) :
    HasDerivAt (fun r => deriv (u r) t) (k * deriv (u y) t) y := by
  have hdt : DifferentiableAt ℝ (u y) t :=
    DifferentiableAt.comp (g := Function.uncurry u) t (hu.differentiableAt two_ne_zero)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) y t).differentiableAt
  have he : (fun s => deriv (fun r => u r s) y) =ᶠ[𝓝 t] (fun s => φ (u y s) - y) :=
    hode.mono fun _ h => h.deriv
  have hd := ((hφ.comp t hdt.hasDerivAt).sub_const y).congr_of_eventuallyEq he
  rw [← hd.deriv]
  exact mixed_partial hu

/-- The moving peak condition gives the initial value of the first variation. -/
theorem peak_normalization (hu : DifferentiableAt ℝ (Function.uncurry u) (φ t,t))
    (hp : ∀ᶠ s in 𝓝 t, u (φ s) s = s) (hφ : DifferentiableAt ℝ φ t)
    (hdy : HasDerivAt (fun r => u r t) 0 (φ t)) :
    deriv (u (φ t)) t = 1 := by
  let D := fderiv ℝ (Function.uncurry u) (φ t,t)
  have h₁ : HasDerivAt (fun r => u r t) (D (1,0)) (φ t) :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq (φ t)
      ((hasDerivAt_id' (φ t)).prodMk (hasDerivAt_const (φ t) t)) rfl
  have h₂ : HasDerivAt (u (φ t)) (D (0,1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t (φ t)).prodMk (hasDerivAt_id' t)) rfl
  have h₃ : HasDerivAt (fun s => u (φ s) s) (D (deriv φ t,1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq t (hφ.hasDerivAt.prodMk (hasDerivAt_id' t)) rfl
  have hz := h₃.unique ((hasDerivAt_id' t).congr_of_eventuallyEq hp)
  have hsplit : (deriv φ t, (1 : ℝ)) = (0,1) + deriv φ t • ((1,0) : ℝ × ℝ) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, h₁.unique hdy, mul_zero, add_zero] at hz
  exact h₂.deriv.trans hz

/-- For a jointly C² solution and a continuous choice of transverse
inverse, all four differential identities follow from the local equation.
The first variation is obtained here by exchanging partial derivatives. -/
theorem laws_of_flow (hs : Solves u Y h t)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (Y h t,t))
    (hc : ContinuousAt (Function.uncurry Y) (h,t))
    (hode : ∀ᶠ p : ℝ × ℝ in 𝓝 (Y h t,t),
      HasDerivAt (fun r => u r p.2) (φ (u p.1 p.2) - p.1) p.1)
    (hne : φ h - Y h t ≠ 0) (hφ : HasDerivAt φ k h) :
    Laws (gap φ Y) (speed Y) h t k (deriv (u (Y h t)) t) := by
  have ht : Tendsto (fun s => (Y h t,s)) (𝓝 t) (𝓝 (Y h t,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hy : Tendsto (fun r => (r,t)) (𝓝 (Y h t)) (𝓝 (Y h t,t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hp : u (Y h t) t = h := hs.self_of_nhds
  exact signed_laws hs (hu.of_le (by norm_num)) hc (hy.eventually hode) hne hφ
    (first_variation hu (ht.eventually hode) (hp.symm ▸ hφ))

/-- Smoothness of the endpoint distances in the peak parameter does
not require differentiability of the profile with respect to height. -/
theorem endpoint_smooth (hn : n ≠ 0)
    (hu : ContDiffAt ℝ n (Function.uncurry u) (Y h t,t))
    (hdy : HasDerivAt (fun r => u r t) (φ h - Y h t) (Y h t))
    (hne : φ h - Y h t ≠ 0) (hs : Solves u Y h t)
    (hc : ContinuousAt (Function.uncurry Y) (h,t)) :
    ContDiffAt ℝ n (fun s => Y h s - φ h) t ∧
      ContDiffAt ℝ n (fun s => φ h - Y h s) t := by
  have hy := branch_smooth hn hu hdy hne hs hc
  have hy' : ContDiffAt ℝ n (Y h) t := ContDiffAt.comp (g := Function.uncurry Y)
    t hy (show ContDiffAt ℝ n (fun s => (h,s)) t by fun_prop)
  exact ⟨hy'.sub contDiffAt_const, contDiffAt_const.sub hy'⟩

open Set MeasureTheory

/-- Exponential transport of the first variation between any two ordered
ordinates. The coefficient may have integrable endpoint singularities. -/
theorem variation_transport {a b : ℝ} {P K : ℝ → ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b))
    (hK : ContinuousOn K (Ioo a b)) (hKi : IntervalIntegrable K volume a b)
    (hP' : ∀ x ∈ Ioo a b, HasDerivAt P (K x * P x) x) :
    P b = P a * Real.exp (∫ x in a..b, K x) := by
  let F : ℝ → ℝ := fun x => ∫ y in a..x, K y
  have hF : ContinuousOn F (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hKi left_mem_uIcc
  have hF' (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (K x) x := by
    refine intervalIntegral.integral_hasDerivAt_right (a := a) (b := x) (f := K) ?_ ?_ ?_
    · apply hKi.mono_set
      rw [uIcc_of_le hx.1.le, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hx.2.le
    · exact hK.stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hK.continuousAt (isOpen_Ioo.mem_nhds hx)
  let G : ℝ → ℝ := fun x => P x * Real.exp (-F x)
  have hG : ContinuousOn G (Icc a b) := hP.mul hF.neg.rexp
  have hG' : ∀ x ∈ Ioo a b, HasDerivAt G ((fun _ : ℝ => (0 : ℝ)) x) x := by
    intro x hx
    convert! (hP' x hx).mul (hF' x hx).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG hG'
    intervalIntegrable_const
  have hzero : F a = 0 := intervalIntegral.integral_same
  change (∫ _ in a..b, (0 : ℝ)) = P b * Real.exp (-F b) - P a * Real.exp (-F a) at h
  rw [intervalIntegral.integral_zero, hzero, neg_zero, Real.exp_zero, mul_one,
    Real.exp_neg, ← div_eq_mul_inv] at h
  exact (div_eq_iff (Real.exp_pos (F b)).ne').mp (sub_eq_zero.mp h.symm)

/-- Positivity propagates from the peak in either ordinate direction. -/
theorem variation_positive_iff {a b : ℝ} {P K : ℝ → ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b))
    (hK : ContinuousOn K (Ioo a b)) (hKi : IntervalIntegrable K volume a b)
    (hP' : ∀ x ∈ Ioo a b, HasDerivAt P (K x * P x) x) :
    0 < P b ↔ 0 < P a := by
  rw [variation_transport hab hP hK hKi hP']
  exact ⟨fun h => pos_of_mul_pos_left h (Real.exp_pos _).le,
    fun h => mul_pos h (Real.exp_pos _)⟩

end
end Septic.Inverse
end
