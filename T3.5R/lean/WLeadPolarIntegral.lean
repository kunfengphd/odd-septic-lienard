import WLeadPolar
import WLeadCycle

/-! A periodic primitive gives the full-period integral directly.
It avoids introducing numerical quadrature or a coefficient table. -/
open Real intervalIntegral
noncomputable section
namespace Rotor.Drift.Polar

def primitive (t θ : ℝ) :=
  Seventh.C t/2 * θ + sin θ * cos θ * S t (cos θ ^ 2)

theorem derivative (t θ : ℝ) :
    HasDerivAt (primitive t) (T t (cos θ ^ 2)) θ := by
  have hc := hasDerivAt_cos θ
  have hs := hasDerivAt_sin θ
  have hd := (deriv_S t _).comp θ (hc.pow 2)
  have H := ((hasDerivAt_id' θ).const_mul (Seventh.C t/2)).add ((hs.mul hc).mul hd)
  rw [third]
  convert! H using 1
  norm_num
  linear_combination (S t (cos θ ^ 2) + 2*cos θ^2*s t (cos θ ^ 2)) * Real.sin_sq_add_cos_sq θ

theorem full_period (t : ℝ) :
    (∫ θ in 0..2*π, T t (cos θ ^ 2)) / π =
      (343/301989888)*(500*t^3-475*t^2+205*t-41) := by
  have hc : Continuous (fun θ : ℝ => T t (cos θ ^ 2)) := by
    rw [show (fun θ : ℝ => T t (cos θ ^ 2)) =
      (fun θ => Seventh.C t/2 + ((2*cos θ^2-1)*S t (cos θ^2) -
        2*cos θ^2*(1-cos θ^2)*s t (cos θ^2))) from funext fun θ => third t (cos θ^2)]
    have hS : Continuous (S t) := continuous_iff_continuousAt.mpr
      fun z => (deriv_S t z).continuousAt
    have hs : Continuous (s t) := by unfold s; fun_prop
    fun_prop
  have hv := integral_eq_sub_of_hasDerivAt (fun θ _ => derivative t θ)
    (hc.intervalIntegrable 0 (2*π))
  rw [hv]
  simp only [primitive,Real.sin_two_pi,Real.sin_zero,zero_mul,mul_zero,add_zero,sub_zero]
  rw [Seventh.C]
  field_simp

end Rotor.Drift.Polar
end
