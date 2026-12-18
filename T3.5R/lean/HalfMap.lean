module

public import Return
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

/-!
# Recovering the half-return from endpoint coordinates

The derivative of a function on the section pulls back to the differential
operator (1/A') d/dt. Applying this identity three times gives the regularity
required for multiplicity comparison without assuming differentiability of R.
-/

open Set Filter
open scoped Topology

namespace Septic.ReturnMap

noncomputable section

variable {I : Set ℝ} {A B R D : ℝ → ℝ} {t : ℝ}

theorem Regular.strict (ha : Regular A t) : HasStrictDerivAt A (deriv A t) t :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (ha.first.mono fun _ h => h.hasDerivAt) ha.second.self_of_nhds.continuousAt

/-- Differentiation in the section coordinate, written in the peak coordinate. -/
def sectionDeriv (A B : ℝ → ℝ) : ℝ → ℝ := deriv B / deriv A

theorem section_hasDerivAt (ha : Regular A t) (hb : DifferentiableAt ℝ B t)
    (hu : 0 < deriv A t) (he : (R ∘ A) =ᶠ[𝓝 t] B) :
    HasDerivAt R (sectionDeriv A B t) (A t) := by
  let G := ha.strict.localInverse A (deriv A t) t hu.ne'
  have left : ∀ᶠ x in 𝓝 t, G (A x) = x := ha.strict.eventually_left_inverse hu.ne'
  have inv : HasDerivAt G (deriv A t)⁻¹ (A t) :=
    (ha.strict.to_localInverse hu.ne').hasDerivAt
  have hcomp : R =ᶠ[𝓝 (A t)] B ∘ G := by
    rw [← ha.strict.map_nhds_eq hu.ne']
    apply eventually_map.mpr
    filter_upwards [left, he] with x hx ex
    change R (A x) = B (G (A x))
    rw [hx]
    exact ex
  have db : HasDerivAt B (deriv B t) (G (A t)) := by
    rw [left.self_of_nhds]
    exact hb.hasDerivAt
  change HasDerivAt R (deriv B t / deriv A t) (A t)
  rw [div_eq_mul_inv]
  exact (db.comp (A t) inv).congr_of_eventuallyEq hcomp

theorem sectionDeriv_diff (ha : Regular A t) (hb : Regular B t) (hu : 0 < deriv A t) :
    DifferentiableAt ℝ (sectionDeriv A B) t :=
  hb.second.self_of_nhds.div ha.second.self_of_nhds hu.ne'

theorem sectionDeriv_twice_diff (ha : Regular A t) (hb : Regular B t) (hu : 0 < deriv A t) :
    DifferentiableAt ℝ (sectionDeriv A (sectionDeriv A B)) t := by
  have du := ha.second.self_of_nhds
  have dv := hb.second.self_of_nhds
  have he : deriv (sectionDeriv A B) =ᶠ[𝓝 t]
      ((deriv (deriv B) * deriv A - deriv B * deriv (deriv A)) / (deriv A ^ 2)) := by
    filter_upwards [ha.second, hb.second, du.continuousAt.eventually_ne hu.ne'] with x u v hn
    exact (v.hasDerivAt.div u.hasDerivAt hn).deriv
  have hn : (deriv A ^ 2) t ≠ 0 := pow_ne_zero 2 hu.ne'
  have dn := (hb.third.mul du).sub (dv.mul ha.third)
  exact ((dn.div (du.pow 2) hn).congr_of_eventuallyEq he).div du hu.ne'

/-- The image of an open peak set is open at every realized section point. -/
theorem section_open (ho : IsOpen I) (hA : ∀ t ∈ I, Regular A t)
    (hu : ∀ t ∈ I, 0 < deriv A t) : IsOpen (A '' I) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht, rfl⟩
  rw [← (hA t ht).strict.map_nhds_eq (hu t ht).ne']
  exact image_mem_map (ho.mem_nhds ht)

theorem half_regular (ho : IsOpen I) (hA : ∀ t ∈ I, Regular A t)
    (hB : ∀ t ∈ I, Regular B t) (hu : ∀ t ∈ I, 0 < deriv A t)
    (hr : ∀ t ∈ I, R (A t) = B t) (ht : t ∈ I) : Regular R (A t) := by
  have localEq : ∀ {f g : ℝ → ℝ}, (∀ x ∈ I, f (A x) = g x) →
      ∀ x ∈ I, (f ∘ A) =ᶠ[𝓝 x] g := by
    intro f g h x hx
    filter_upwards [ho.mem_nhds hx] with y hy
    exact h y hy
  have d₁ : ∀ x ∈ I, HasDerivAt R (sectionDeriv A B x) (A x) :=
    fun x hx => section_hasDerivAt (hA x hx) (hB x hx).first.self_of_nhds
      (hu x hx) (localEq hr x hx)
  have e₁ := localEq (f := deriv R) (g := sectionDeriv A B) (fun x hx => (d₁ x hx).deriv)
  have d₂ : ∀ x ∈ I, HasDerivAt (deriv R) (sectionDeriv A (sectionDeriv A B) x) (A x) :=
    fun x hx => section_hasDerivAt (hA x hx)
      (sectionDeriv_diff (hA x hx) (hB x hx) (hu x hx)) (hu x hx) (e₁ x hx)
  have e₂ := localEq (f := deriv (deriv R)) (g := sectionDeriv A (sectionDeriv A B))
    (fun x hx => (d₂ x hx).deriv)
  have hn := (section_open ho hA hu).mem_nhds (mem_image_of_mem A ht)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hn] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (d₁ x hx).differentiableAt
  · filter_upwards [hn] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (d₂ x hx).differentiableAt
  · exact (section_hasDerivAt (hA t ht)
      (sectionDeriv_twice_diff (hA t ht) (hB t ht) (hu t ht)) (hu t ht)
      (e₂ t ht)).differentiableAt

theorem endpoint_strictMonoOn (hI : I.OrdConnected)
    (hu : ∀ t ∈ I, 0 < deriv A t) : StrictMonoOn A I := by
  apply strictMonoOn_of_deriv_pos hI.convex
  · exact fun x hx => (differentiableAt_of_deriv_ne_zero (hu x hx).ne').continuousAt.continuousWithinAt
  · exact fun x hx => hu x (interior_subset hx)

/-- If both ordinates are strictly increasing in the peak parameter,
the half-return is strictly increasing on the realized section. -/
theorem mono_on_image {I : Set ℝ} (ha : StrictMonoOn A I) (hb : StrictMonoOn B I)
    (h : ∀ t ∈ I, R (A t) = B t) : StrictMonoOn R (A '' I) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [h x hx, h y hy]
  exact hb hx hy ((ha.lt_iff_lt hx hy).mp hxy)

/-- It suffices that both successive section points be realized as
initial ordinates. This avoids any extensions outside the section. -/
theorem matched_of_image {I : Set ℝ} (ha : StrictMonoOn A I) (hb : StrictMonoOn B I)
    (h : ∀ t ∈ I, R (A t) = B t) (ht : t ∈ I) (hbt : B t ∈ A '' I)
    (hz : displacement R (A t) = 0) : A t = B t :=
  matched_on (A := A) (B := B) (t := t) (mono_on_image ha hb h)
    (mem_image_of_mem A ht) hbt (h t ht) hz

theorem half_strictMonoOn (hI : I.OrdConnected)
    (hu : ∀ t ∈ I, 0 < deriv A t) (hv : ∀ t ∈ I, 0 < deriv B t)
    (hr : ∀ t ∈ I, R (A t) = B t) : StrictMonoOn R (A '' I) :=
  mono_on_image (endpoint_strictMonoOn hI hu) (endpoint_strictMonoOn hI hv) hr

/-- There is a regular increasing half-map on the realized section.
Its values outside the image of A are immaterial. -/
theorem half_exists (ho : IsOpen I) (hI : I.OrdConnected)
    (hA : ∀ t ∈ I, Regular A t) (hB : ∀ t ∈ I, Regular B t)
    (hu : ∀ t ∈ I, 0 < deriv A t) (hv : ∀ t ∈ I, 0 < deriv B t) :
    ∃ R : ℝ → ℝ, (∀ t ∈ I, R (A t) = B t) ∧ StrictMonoOn R (A '' I) ∧
      ∀ s ∈ A '' I, Regular R s ∧ 0 < deriv R s := by
  let R := B ∘ Function.invFunOn A I
  have hr : ∀ t ∈ I, R (A t) = B t := by
    intro t ht
    exact congrArg B ((endpoint_strictMonoOn hI hu).injOn.leftInvOn_invFunOn ht)
  refine ⟨R, hr, half_strictMonoOn hI hu hv hr, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have reg := half_regular ho hA hB hu hr ht
  refine ⟨reg, return_positive (hA t ht) reg (hu t ht) (hv t ht) ?_⟩
  filter_upwards [ho.mem_nhds ht] with x hx
  exact hr x hx

/-- On the overlap where both section hits are realized, no matching
or smoothness assumption on R is needed beyond the endpoint identity. -/
theorem return_order_on (ho : IsOpen I) (hI : I.OrdConnected)
    (hA : ∀ t ∈ I, Regular A t) (hB : ∀ t ∈ I, Regular B t)
    (hu : ∀ t ∈ I, 0 < deriv A t) (hv : ∀ t ∈ I, 0 < deriv B t)
    (hr : ∀ t ∈ I, R (A t) = B t)
    (ht : t ∈ I) (ha : 0 < A t) (hbt : B t ∈ A '' I)
    (hz : displacement R (A t) = 0)
    (hd : D =ᶠ[𝓝 t] fun x => (A x ^ 2 - B x ^ 2) / 2) :
    SameOrder (displacement R) (A t) D t := by
  have e := matched_of_image (endpoint_strictMonoOn hI hu) (endpoint_strictMonoOn hI hv)
    hr ht hbt hz
  refine return_order (hA t ht) (hB t ht) (half_regular ho hA hB hu hr ht)
    ha (hu t ht) (hv t ht) e ?_ hd
  filter_upwards [ho.mem_nhds ht] with x hx
  exact hr x hx

end

end Septic.ReturnMap
