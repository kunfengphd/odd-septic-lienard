import CaptureUnique

/-! A synchronous second-mode orbit in the forced two-mode model.

The two deterministic force components are matched, with a common phase.
This is a change of variables in the full Carathéodory equations. The
small-load hypothesis applies only to the residuals f,g. -/
open Set MeasureTheory Real
noncomputable section
namespace Rotor.Sync
open Trap

variable {a b c v A φ t : ℝ} {x p w y f g x' p' w' y' : ℝ → ℝ}

def angle (φ t : ℝ) := (8/3)*t + φ
def S (A φ t : ℝ) := A * sin (angle φ t)
def H (A φ t : ℝ) := (8/3)*A * cos (angle φ t)
def first (A φ : ℝ) (f : ℝ → ℝ) (t : ℝ) := -0.015*H A φ t + f t
def second (A φ : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  A*((185/36)*sin (angle φ t) + (14/15)*cos (angle φ t)) + g t

theorem d_angle (φ t : ℝ) : HasDerivAt (angle φ) (8/3) t := by
  convert ((hasDerivAt_id' t).const_mul (8/3:ℝ)).add_const φ using 1 <;> first | rfl | ring

theorem d_S (A φ t : ℝ) : HasDerivAt (S A φ) (H A φ t) t := by
  convert (d_angle φ t).sin.const_mul A using 1 <;> first | rfl | (unfold H; ring)

theorem d_H (A φ t : ℝ) : HasDerivAt (H A φ) (-(64/9)*S A φ t) t := by
  convert (d_angle φ t).cos.const_mul ((8/3)*A) using 1 <;> first | rfl | (unfold S; ring)

theorem ac_S (A φ t : ℝ) : AbsolutelyContinuousOnInterval (S A φ) 0 t := by
  have h : ContDiff ℝ 1 (S A φ) := by unfold S angle; fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval

theorem ac_H (A φ t : ℝ) : AbsolutelyContinuousOnInterval (H A φ) 0 t := by
  have h : ContDiff ℝ 1 (H A φ) := by unfold H angle; fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval

/-- In these equations F,G are the total physical force components.
The auxiliary state is initialized at the instantaneous synchronous
state. No total-force smallness is part of the definition. -/
structure Physical (A φ a b c : ℝ) (F G : ℝ → ℝ) (v : ℝ) (x p w y : ℝ → ℝ) : Prop where
  hx : x 0 = 0
  hp : p 0 = v
  hw : w 0 = S A φ 0
  hy : y 0 = H A φ 0
  sol : ∀ t ≥ 0, AbsolutelyContinuousOnInterval x 0 t ∧
    AbsolutelyContinuousOnInterval p 0 t ∧ AbsolutelyContinuousOnInterval w 0 t ∧
    AbsolutelyContinuousOnInterval y 0 t ∧
    ∀ᵐ z, z ∈ Icc 0 t → HasDerivAt x (p z) z ∧
    HasDerivAt p (-x z-damp a b c (x z)*p z+(0.015*y z+F z)) z ∧
    HasDerivAt w (y z) z ∧
    HasDerivAt y (-0.35*y z-12.25*w z+(-0.015*p z+G z)) z

theorem remove_sync (hf : Load f) (hg : Load g)
    (h : Physical A φ a b c (first A φ f) (second A φ g) v x p w y) :
    Trap.Physical a b c f g v x p (w-S A φ) (y-H A φ) := by
  refine ⟨h.hx,h.hp,by simp [h.hw],by simp [h.hy],?_⟩
  intro t ht
  obtain ⟨ax,ap,aw,ay,law⟩ := h.sol t ht
  refine ⟨ht,ax,ap,aw.sub (ac_S A φ t),ay.sub (ac_H A φ t),?_⟩
  filter_upwards [law,hf.bounded,hg.bounded] with z hz h₁ h₂ hj
  obtain ⟨dx,dp,dw,dy⟩ := hz hj
  refine ⟨dx,?_,dw.sub (d_S A φ z),?_,h₁,h₂⟩
  · convert dp using 1
    simp only [first,Pi.sub_apply]
    ring
  · convert dy.sub (d_H A φ z) using 1 <;>
      first | rfl | (simp only [second,S,H,Pi.sub_apply]; ring)

theorem restore_sync (A φ : ℝ) (h : Trap.Physical a b c f g v x p w y) :
    Physical A φ a b c (first A φ f) (second A φ g) v x p (w+S A φ) (y+H A φ) := by
  refine ⟨h.hx,h.hp,by simp [h.hw],by simp [h.hy],?_⟩
  intro t ht
  have r := h.sol t ht
  refine ⟨r.acX,r.acV,r.acW.add (ac_S A φ t),r.acY.add (ac_H A φ t),?_⟩
  filter_upwards [r.dyn] with z hz hj
  obtain ⟨dx,dp,dw,dy,_,_⟩ := hz hj
  refine ⟨dx,?_,dw.add (d_S A φ z),?_⟩
  · convert dp using 1
    simp only [first,Pi.add_apply]
    ring
  · convert dy.add (d_H A φ z) using 1 <;>
      first | rfl | (simp only [second,S,H,Pi.add_apply]; ring)

theorem physical_iff (hf : Load f) (hg : Load g) :
    Physical A φ a b c (first A φ f) (second A φ g) v x p w y ↔
    Trap.Physical a b c f g v x p (w-S A φ) (y-H A φ) := by
  refine ⟨remove_sync hf hg,fun h => ?_⟩
  simpa only [sub_add_cancel] using restore_sync A φ h

theorem unique (hf : Load f) (hg : Load g)
    (h : Physical A φ a b c (first A φ f) (second A φ g) v x p w y)
    (k : Physical A φ a b c (first A φ f) (second A φ g) v x' p' w' y') (ht : 0 ≤ t) :
    x t = x' t ∧ p t = p' t ∧ w t = w' t ∧ y t = y' t := by
  simpa only [Pi.sub_apply,sub_left_inj] using
    (remove_sync hf hg h).unique (remove_sync hf hg k) hf hg ht

/-- The auxiliary energy bound is relative to the synchronous orbit.
The 150 ms peak observable uses the original first coordinate. -/
def Outcome (A φ a b c : ℝ) (F G : ℝ → ℝ) (v : ℝ) (Q : ℝ → Prop) : Prop :=
  (∃ x p w y, Physical A φ a b c F G v x p w y) ∧
  (∀ x p w y x' p' w' y', Physical A φ a b c F G v x p w y →
    Physical A φ a b c F G v x' p' w' y' →
    ∀ t ≥ 0, x t = x' t ∧ p t = p' t ∧ w t = w' t ∧ y t = y' t) ∧
  ∀ x p w y, Physical A φ a b c F G v x p w y →
    (∀ t ≥ 0, |x t| < 2.2 ∧ |p t| < 3 ∧ auxE (w t-S A φ t) (y t-H A φ t) ≤ 0.0784) ∧
    ∀ s ≥ 5, Q (peak150 x s)

theorem transfer (A φ : ℝ) (hf : Load f) (hg : Load g) {Q : ℝ → Prop}
    (h : Response a b c f g v Q) :
    Outcome A φ a b c (first A φ f) (second A φ g) v Q := by
  obtain ⟨⟨x,p,w,y,u⟩,r⟩ := h
  exact ⟨⟨x,p,w+S A φ,y+H A φ,restore_sync A φ u⟩,
    fun _ _ _ _ _ _ _ _ h k _ ht => unique hf hg h k ht,
    fun _ _ _ _ h => r _ _ _ _ (remove_sync hf hg h)⟩

/-- Equivalent eccentricity of the second-mode projected harmonic in µm,
for the 20 µm displacement scale and the frequency ratio 8/3. -/
def eccentricity (A : ℝ) := 20*(9/64)*A*√((185/36)^2+(14/15)^2)

/-- The equivalent eccentricity is the quadrature amplitude of the
projected second forcing, divided by the square of the frequency ratio. -/
theorem quadrature (A φ t : ℝ) :
    (20*(9/64))^2 * ((second A φ 0 t)^2 + (second A (φ+π/2) 0 t)^2) =
    (eccentricity A)^2 := by
  have e : angle (φ+π/2) t = angle φ t + π/2 := by unfold angle; ring
  simp only [second,Pi.zero_apply,add_zero,e,sin_add_pi_div_two,cos_add_pi_div_two,
    eccentricity,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ (185/36)^2+(14/15)^2 by positivity)]
  linear_combination (20*(9/64))^2 * A^2 * ((185/36)^2+(14/15)^2) *
    Real.sin_sq_add_cos_sq (angle φ t)

theorem micrometres :
    20*(3/40:ℝ) = 1.5 ∧ 1.10 < eccentricity (3/40) ∧ eccentricity (3/40) < 1.11 := by
  let d : ℝ := (185/36)^2+(14/15)^2
  have h : (√d)^2 = d := Real.sq_sqrt (by unfold d; norm_num)
  have hp := Real.sqrt_nonneg d
  have hl : 5.22 < √d := by
    have e : (5.22:ℝ)^2 < d := by unfold d; norm_num
    exact (sq_lt_sq₀ (by norm_num) hp).mp (e.trans_eq h.symm)
  have hu : √d < 5.25 := by
    have e : d < (5.25:ℝ)^2 := by unfold d; norm_num
    exact (sq_lt_sq₀ hp (by norm_num)).mp (h.trans_lt e)
  refine ⟨by norm_num,?_⟩
  change 1.10 < 20*(9/64)*(3/40)*√d ∧ 20*(9/64)*(3/40)*√d < 1.11
  constructor <;> linarith

end Rotor.Sync
end
