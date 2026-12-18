import WLeadLimit

open Real intervalIntegral
noncomputable section
namespace Rotor.WLead
open VarFlow

def cubic (d a b c z : ℝ) := c + 3/4*b*z + 5/8*a*z^2 + 35/64*d*z^3

theorem energy_cubic (l : Tail) (w d : ℝ) (hl : ∀ x, high l w x = d*x^7)
    (a b c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun η => energy l ((w,η,a,b,c),z/2))
      (cubic d a b c z * (π*z/2)) 0 := by
  let U (j : ℕ) (t : ℝ) := wave z t ^ 2 * wave z t ^ (2*j)
  have hu (j : ℕ) : Continuous (U j) := by unfold U wave; fun_prop
  have hm (j : ℕ) : (∫ t in -(π/2)..π/2, U j t) = π/2 * z * lam j * z^j := by
    unfold U wave
    rw [harmonic_moment j,Real.sq_sqrt hz.le]
  have e (t : ℝ) : powerLoss l (w,0,a,b,c) (wave z t) =
      d * U 3 t + a * U 2 t + b * U 1 t + c * U 0 t := by
    simp only [powerLoss,hl,U]
    ring
  have he : (∫ t in -(π/2)..π/2, powerLoss l (w,0,a,b,c) (wave z t)) =
      cubic d a b c z * (π*z/2) := by
    simp only [e]
    rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul,hm,hm,hm,hm,lam_zero,lam_one,lam_two,lam_three]
    · unfold cubic
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [← he]
  exact energy_derivative l w a b c hz

theorem cubic_d (d a b c : ℝ) :
    deriv (cubic d a b c) = fun z => 3/4*b + (5/4)*a*z + (105/64)*d*z^2 := by
  funext z
  have h := hasDerivAt_id' z
  have h' := (((h.const_mul ((3:ℝ)/4*b)).const_add c).add
    ((h.pow 2).const_mul ((5:ℝ)/8*a))).add ((h.pow 3).const_mul ((35:ℝ)/64*d))
  convert! h'.deriv using 1
  norm_num
  ring

theorem cubic_dd (d a b c : ℝ) :
    deriv (deriv (cubic d a b c)) = fun z => 5/4*a + (105/32)*d*z := by
  rw [cubic_d]
  funext z
  have h := hasDerivAt_id' z
  have h' := ((h.const_mul ((5:ℝ)/4*a)).const_add (3/4*b)).add
    ((h.pow 2).const_mul ((105:ℝ)/64*d))
  convert! h'.deriv using 1
  norm_num
  ring

structure DoubleZero (G : ℝ → ℝ → ℝ) (b z : ℝ) : Prop where
  root : G b z = 0
  stationary : deriv (G b) z = 0
  strict : deriv (deriv (G b)) z ≠ 0
  parameter : deriv (fun u => G u z) b ≠ 0

def firstG (b : ℝ) := cubic 1 (-1) b 0
def secondG (c : ℝ) := cubic 1 0 (-1) c
def thirdG (c : ℝ) := cubic 0 1 (-1) c

theorem first_double : DoubleZero firstG (5/21) (4/7) := by
  constructor
  · norm_num [firstG,cubic]
  · rw [firstG,cubic_d]
    norm_num
  · rw [firstG,cubic_dd]
    norm_num
  · let k := (4/7:ℝ)
    have hu := (((((hasDerivAt_id' (5/21:ℝ)).const_mul (3/4)).mul_const k).const_add 0).add_const
      (5/8*(-1)*k^2)).add_const (35/64*1*k^3)
    change deriv (fun u => firstG u k) _ ≠ 0
    exact (congrArg (fun v => v ≠ 0) hu.deriv).mpr (by unfold k; norm_num)

theorem vary_c (d a b z c : ℝ) : deriv (fun t => cubic d a b t z) c = 1 := by
  exact ((((hasDerivAt_id' c).add_const (3/4*b*z)).add_const
    (5/8*a*z^2)).add_const (35/64*d*z^3)).deriv

theorem second_double : DoubleZero secondG (2/√35) (4/√35) := by
  have hp : 0 < √(35:ℝ) := by positivity
  have hs : √(35:ℝ)^2 = 35 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold secondG cubic
    field_simp
    nlinarith
  · rw [secondG,cubic_d]
    field_simp
    nlinarith
  · rw [secondG,cubic_dd]
    exact ne_of_gt (by positivity)
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

theorem third_double : DoubleZero thirdG (9/40) (3/5) := by
  constructor
  · norm_num [thirdG,cubic]
  · rw [thirdG,cubic_d]
    norm_num
  · rw [thirdG,cubic_dd]
    norm_num
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

end Rotor.WLead
end
