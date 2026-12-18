import TurnUniversal
import TurnNormalize

/-! The hypotheses of the local lemma imply compact approximation
of the normalized drift. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

def scale (κ E : ℝ) := (κ*E)^((3:ℝ)⁻¹)

variable {δ m M K D κ E ρ B R : ℝ} {X g : ℝ → ℝ → ℝ}

theorem scale_pos (hκ : 0 < κ) (hE : 0 < E) : 0 < scale κ E :=
  Real.rpow_pos_of_pos (mul_pos hκ hE) _

theorem scale_cube (hκ : 0 < κ) (hE : 0 < E) : scale κ E ^ 3 = κ*E := by
  simpa only [Nat.cast_ofNat,scale] using
    Real.rpow_inv_natCast_pow (mul_pos hκ hE).le (show (3:ℕ) ≠ 0 by decide)

theorem lengths (hκ : 0 < κ) : Tendsto (fun E => scale κ E ^ 2) atTop atTop := by
  have hs : Tendsto (scale κ) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (3:ℝ)⁻¹)).comp
      (tendsto_id.const_mul_atTop hκ)
  exact (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp hs

structure Profile (X g : ℝ → ℝ → ℝ) (δ m M K D κ : ℝ) : Prop where
  span : 0 < δ
  low : 0 < m
  second : 0 ≤ D
  bend : 0 < κ
  ode : ∀ᶠ E in atTop, Local (X E) (g E) δ m M K D E
  curvature : Tendsto (fun E => deriv (g E) 0) atTop (𝓝 κ)

namespace Profile

variable (h : Profile X g δ m M K D κ)
include h

theorem grow : Tendsto (fun E => δ*scale κ E ^ 2) atTop atTop :=
  (lengths h.bend).const_mul_atTop h.span

theorem approx (R : ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ E in atTop, Close (variableG (scale κ E) κ (g E)) R η := by
  have hκ := h.bend
  have hc : Tendsto (fun E => D*(R/scale κ E ^ 2) + |deriv (g E) 0 - κ|) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun E => R/scale κ E ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (lengths hκ)
    simpa only [mul_zero,sub_self,abs_zero,add_zero] using
      (h₁.const_mul D).add (h.curvature.sub_const κ).abs
  have ht : Tendsto (fun E =>
      (D*(R/scale κ E ^ 2) + |deriv (g E) 0 - κ|)/κ * R) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (hc.div_const κ).mul_const R
  filter_upwards [h.ode,ht.eventually (gt_mem_nhds hη),h.grow.eventually
    (eventually_ge_atTop R),eventually_gt_atTop 0] with E he hh hr hE
  intro z hz
  have hs := scale_pos hκ hE
  obtain ⟨y,hy,hy',heq⟩ := he.sample hs h.span (Icc_subset_Icc (neg_le_neg hr) hr hz) κ
  have hz' : |z| ≤ R := abs_le.mpr hz
  have h₁ : |deriv (g E) y - κ| ≤ D*(R/scale κ E ^ 2) + |deriv (g E) 0 - κ| := by
    apply (abs_sub_le _ (deriv (g E) 0) _).trans
    exact add_le_add ((he.slope_loss h.span hy).trans (mul_le_mul_of_nonneg_left
      (hy'.trans (div_le_div_of_nonneg_right hz' (sq_nonneg _))) h.second)) le_rfl
  rw [heq,show deriv (g E) y / κ * z - z = (deriv (g E) y - κ)/κ * z by
    field_simp,abs_mul,abs_div,abs_of_pos hκ]
  exact (mul_le_mul (div_le_div_of_nonneg_right h₁ hκ.le) hz' (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans h₁) hκ.le)).trans (le_of_lt hh)

def envelope (δ m M K κ : ℝ) := max 1 (max (κ/m) (max (M/κ) (K*δ*κ)))

theorem arcs : ∀ᶠ E in atTop, Arc (variableX (scale κ E) (X E))
    (variableG (scale κ E) κ (g E)) (variableP (scale κ E) E (g E))
    (δ*scale κ E ^ 2) (envelope δ m M K κ) := by
  let b := envelope δ m M K κ
  have hm : κ/m ≤ b := le_max_of_le_right (le_max_left _ _)
  have hM : max (M/κ) (K*δ*κ) ≤ b := le_max_of_le_right (le_max_right _ _)
  have ha := one_div_le_one_div_of_le (div_pos h.bend h.low) hm
  rw [one_div (κ/m),inv_div] at ha
  filter_upwards [h.ode,h.grow.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with E he hr hE
  exact he.normalize h.span h.bend (scale_pos h.bend hE)
    (scale_cube h.bend hE) hr (le_max_left _ _) ha
    (le_of_max_le_left hM) (le_of_max_le_right hM)

def family (h : Profile X g δ m M K D κ) : Family where
  V := fun E => variableX (scale κ E) (X E)
  G := fun E => variableG (scale κ E) κ (g E)
  P := fun E => variableP (scale κ E) E (g E)
  radius := fun E => δ*scale κ E ^ 2
  B := envelope δ m M K κ
  grow := h.grow
  arc := h.arcs
  approx := fun R _ => h.approx R

end Profile
end Rotor.Turn
end
