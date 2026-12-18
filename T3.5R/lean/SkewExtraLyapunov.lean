import CaptureUnique
import Skew

/-! A strict Lyapunov estimate for the unforced second calibration.
In translated coordinates, V is the paper's energy. Its sublevel set
gives an upper bound K for the friction gain. A cross term then controls
both missing coordinates. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Skew
open Trap

def gain (a b c x : ℝ) := 0.015*(x^6 + a*x^4 + b*x^2 + c)
def V (x y w z : ℝ) := x^2 + y^2 + w^2 + (4/49)*z^2
def D (q x w : ℝ) := -2*(q*x^2 + 0.35*w^2)
def weight (K : ℝ) := 10000*(K+1)
def L (K x y w z : ℝ) := weight K * V x y w z - 2*(x*y) - 2*(w*z)
def R (K q x y w z : ℝ) := weight K * D q x w -
  2*((y-q*x+0.015*w)*y + x*(-x)) -
  2*((z-0.35*w-0.015*x)*z + w*(-12.25*w))

variable {a b c K q t : ℝ} {x y w z : ℝ → ℝ}

theorem B_floor (p : Calibration a b c 12) (u : ℝ) : 0.0006 ≤ gain a b c u := by
  have ha : a^2 ≤ (6.901:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr
      (abs_le.mpr ⟨p.box.ha,by linarith [p.box.ha']⟩)
  have hb : 0 ≤ b-a^2/4 := by linarith [abs_le.mp p.hb]
  have h : 0 ≤ u^2*((u^2+a/2)^2+(b-a^2/4)) :=
    mul_nonneg (sq_nonneg u) (add_nonneg (sq_nonneg _) hb)
  unfold gain
  linarith only [h,p.box.hc]

theorem V_nonneg (x y w z : ℝ) : 0 ≤ V x y w z := by
  unfold V
  positivity

theorem D_nonpos (hq : 0.0006 ≤ q) (x w : ℝ) : D q x w ≤ 0 := by
  have : 0 ≤ q := by linarith
  unfold D
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem L_nonneg (hK : 0 ≤ K) (x y w z : ℝ) : 0 ≤ L K x y w z := by
  have hk := mul_nonneg hK (V_nonneg x y w z)
  unfold L weight V at *
  linarith only [hk,sq_nonneg (x-y),sq_nonneg (w-z),sq_nonneg x,
    sq_nonneg y,sq_nonneg w,sq_nonneg z]

theorem strict_rate (hq : 0.0006 ≤ q) (hu : q ≤ K) (x y w z : ℝ) :
    R K q x y w z + V x y w z ≤ 0 := by
  have h₁ : 0 ≤ q := by linarith
  have h₂ : 0 ≤ K := h₁.trans hu
  have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg h₁ (sq_nonneg x))
  have h₄ := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
  unfold R weight V D
  linarith only [sq_nonneg (y-q*x+0.015*w),sq_nonneg (q*x+0.015*w),
    sq_nonneg (z-0.35*w-0.015*x),sq_nonneg (0.35*w-0.015*x),
    h₃,h₄,mul_nonneg h₂ (mul_nonneg h₁ (sq_nonneg x)),mul_nonneg h₂ (sq_nonneg w),
    sq_nonneg x,sq_nonneg w,sq_nonneg z]

/-- The translated equations, in the order x,Y,w,Z. -/
structure Law (a b c : ℝ) (x y w z : ℝ → ℝ) (t : ℝ) : Prop where
  dx : HasDerivAt x (y t-gain a b c (x t)*x t+0.015*w t) t
  dy : HasDerivAt y (-x t) t
  dw : HasDerivAt w (z t-0.35*w t-0.015*x t) t
  dz : HasDerivAt z (-12.25*w t) t

theorem Law.energy (h : Law a b c x y w z t) :
    HasDerivAt (fun u => V (x u) (y u) (w u) (z u))
      (D (gain a b c (x t)) (x t) (w t)) t := by
  apply ((((h.dx.pow 2).add (h.dy.pow 2)).add (h.dw.pow 2)).add
    ((h.dz.pow 2).const_mul (4/49))).congr_deriv
  simp only [D,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem Law.strict (h : Law a b c x y w z t) (K : ℝ) :
    HasDerivAt (fun u => L K (x u) (y u) (w u) (z u))
      (R K (gain a b c (x t)) (x t) (y t) (w t) (z t)) t := by
  apply (((h.energy.const_mul (weight K)).sub ((h.dx.mul h.dy).const_mul 2)).sub
    ((h.dw.mul h.dz).const_mul 2)).congr_deriv
  unfold R
  ring

theorem bound_from_zero {f d : ℝ → ℝ}
    (hd : ∀ s ≥ 0, HasDerivAt f (d s) s) (hn : ∀ s ≥ 0, d s ≤ 0) (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  have ha : AntitoneOn f (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs).1).hasDerivWithinAt)
    exact fun s hs => hn s (interior_subset hs).1
  exact ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem energy_bound (p : Calibration a b c 12) (h : ∀ u ≥ 0, Law a b c x y w z u)
    (ht : 0 ≤ t) : V (x t) (y t) (w t) (z t) ≤ V (x 0) (y 0) (w 0) (z 0) :=
  bound_from_zero (fun s hs => (h s hs).energy) (fun s _ => D_nonpos (B_floor p (x s)) _ _) ht

/-- For any nonnegative M, the bound K depends only on the calibration
and M. It is valid for every trajectory with V(0) at most M. -/
theorem gain_bound (a b c M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y w z, V x y w z ≤ M → gain a b c x ≤ K := by
  have hc : Continuous (gain a b c) := by unfold gain; fun_prop
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(M+1)) (M+1)) hc.continuousOn
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro x y w z hv
  have hx : x ∈ Icc (-(M+1)) (M+1) := by
    unfold V at hv
    constructor <;> linarith [sq_nonneg (x-1/2),sq_nonneg (x+1/2),sq_nonneg y,
      sq_nonneg w,sq_nonneg z]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK x hx).trans (le_abs_self _))

/-- Monotonicity of L+tV gives a uniform algebraic decay bound on
every initial sublevel set, with no invariant-set argument. -/
theorem time_bound (p : Calibration a b c 12) (h : ∀ u ≥ 0, Law a b c x y w z u)
    (hK : 0 ≤ K) (hb : ∀ u ≥ 0, gain a b c (x u) ≤ K) (ht : 0 ≤ t) :
    t*V (x t) (y t) (w t) (z t) ≤ L K (x 0) (y 0) (w 0) (z 0) := by
  let f u := L K (x u) (y u) (w u) (z u) + u*V (x u) (y u) (w u) (z u)
  let d u := R K (gain a b c (x u)) (x u) (y u) (w u) (z u) +
    (1*V (x u) (y u) (w u) (z u) + u*D (gain a b c (x u)) (x u) (w u))
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (d u) u :=
    ((h u hu).strict K).add ((hasDerivAt_id' u).mul (h u hu).energy)
  have hn (u : ℝ) (hu : 0 ≤ u) : d u ≤ 0 := by
    unfold d
    rw [one_mul,← add_assoc]
    exact add_nonpos (strict_rate (B_floor p _) (hb u hu) _ _ _ _)
      (mul_nonpos_of_nonneg_of_nonpos hu (D_nonpos (B_floor p _) _ _))
  have he := bound_from_zero hd hn ht
  simp only [f,zero_mul,add_zero] at he
  exact (le_add_of_nonneg_left (L_nonneg hK _ _ _ _)).trans he

end Rotor.Skew
end
