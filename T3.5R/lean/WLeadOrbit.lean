import VarEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Set Filter Real
open scoped Topology
noncomputable section
namespace Rotor.WLead
open VarFlow

variable {l : Tail} {s w a b c z : ℝ}

def harmonic (z t : ℝ) : ℝ × ℝ := (√z * cos t, -(√z * sin t))
def base (w a b c z : ℝ) : Data := ((w,0,a,b,c),z/2)

theorem harmonic_initial (l : Tail) (w a b c z : ℝ) :
    harmonic z 0 = (peak l (base w a b c z)).2 := by
  simp only [harmonic,base,peak,friction,show 2*(z/2)=z by ring]
  simp

theorem harmonic_derivative (l : Tail) (w a b c z t : ℝ) :
    HasDerivAt (harmonic z)
      ((harmonic z t).2 - friction l (w,0,a,b,c) (harmonic z t).1, -(harmonic z t).1) t := by
  have h := ((hasDerivAt_cos t).const_mul (√z)).prodMk
    ((hasDerivAt_sin t).const_mul (√z)).neg
  unfold harmonic
  simpa [friction] using h

theorem harmonic_segment (l : Tail) (w a b c z s : ℝ) :
    Segment l s (peak l (base w a b c z)) (fun t => ((w,0,a,b,c),harmonic z t)) :=
  ⟨Prod.ext rfl (harmonic_initial l w a b c z),fun t _ =>
    (hasDerivAt_const t (w,0,a,b,c)).prodMk (harmonic_derivative l w a b c z t)⟩

theorem harmonic_state (l : Tail) (w a b c z t : ℝ) :
    state l (t,peak l (base w a b c z)) = ((w,0,a,b,c),harmonic z t) :=
  (harmonic_segment l w a b c z t).eval

theorem harmonic_positive (hz : 0 < z) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    0 < (harmonic z (u*(π/2))).1 := by
  have hπ : 0 < π/2 := by positivity
  have h₁ := (neg_lt_zero.mpr hπ).trans_le (mul_nonneg hu.1 hπ.le)
  have h₂ := mul_lt_of_lt_one_left hπ hu.2
  exact mul_pos (Real.sqrt_pos.mpr hz) (Real.cos_pos_of_mem_Ioo ⟨by linarith,h₂⟩)

theorem harmonic_hits (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    PhysicalHit l (peak l (base w a b c z)) (-(π/2)) (√z) ∧
    PhysicalHit l (peak l (base w a b c z)) (π/2) (-(√z)) := by
  have h := (Real.sqrt_pos.mpr hz).ne'
  constructor
  · refine ⟨harmonic z,harmonic_initial _ _ _ _ _ _,fun t _ =>
      harmonic_derivative _ _ _ _ _ _ t,?_,?_,h,?_⟩
    · simp [harmonic]
    · simp [harmonic]
    · intro u hu
      simpa [harmonic] using harmonic_positive hz hu
  · refine ⟨harmonic z,harmonic_initial _ _ _ _ _ _,fun t _ =>
      harmonic_derivative _ _ _ _ _ _ t,?_,?_,neg_ne_zero.mpr h,fun _ hu => harmonic_positive hz hu⟩
    · simp [harmonic]
    · simp [harmonic]

theorem domain_zero (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    ((w,0,a,b,c),z/2) ∈ domain l := by
  obtain ⟨hu,hv⟩ := harmonic_hits l w a b c hz
  exact ⟨_,half_pos hz,_,_,_,_,neg_lt_zero.mpr (half_pos pi_pos),half_pos pi_pos,hu,hv,rfl⟩

theorem energy_zero (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    energy l ((w,0,a,b,c),z/2) = 0 := by
  obtain ⟨hu,hv⟩ := harmonic_hits l w a b c hz
  have h := energy_eq hu hv (neg_lt_zero.mpr (half_pos pi_pos)) (half_pos pi_pos)
  exact h.trans (by ring)

theorem times_zero (l : Tail) (w a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    duration l (-1) ((w,0,a,b,c),z/2) = -(π/2) ∧
    duration l 1 ((w,0,a,b,c),z/2) = π/2 := by
  obtain ⟨hu,hv⟩ := harmonic_hits l w a b c hz
  exact ⟨duration_eq (physical_iff.mp hu).1 (by simpa using half_pos pi_pos),
    duration_eq (physical_iff.mp hv).1 (by simpa using half_pos pi_pos)⟩
end Rotor.WLead
end
