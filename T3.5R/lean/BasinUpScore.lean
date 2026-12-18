import BasinUp

/-! A continuous signed function for the right graph and its reflected
left graph. Real.sqrt is zero on the negative half line. The last term
excludes all spurious axis points above and below the two intercepts. -/
open Set
noncomputable section
namespace Rotor.DGlobal

def planeScore (p : ℝ) (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  (z.1 + Real.sqrt (2*g (-z.2))) * (z.1 - Real.sqrt (2*g z.2)) +
  max 0 (|z.2|-p)

variable {p x y : ℝ} {g : ℝ → ℝ}

theorem plane_cont (p : ℝ) (hg : Continuous g) : Continuous (planeScore p g) := by
  unfold planeScore
  fun_prop

theorem plane_reflect (p : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    planeScore p g (-x,-y) = planeScore p g (x,y) := by
  simp only [planeScore,neg_neg,abs_neg]
  ring

theorem right_score (pos : ∀ z, 0 < g z ↔ |z| < p)
    (neg : ∀ z, g z < 0 ↔ p < |z|) (zero : ∀ z, g z = 0 ↔ |z| = p)
    (hx : 0 ≤ x) (y : ℝ) :
    (planeScore p g (x,y) < 0 ↔ x^2/2 < g y) ∧
    (0 < planeScore p g (x,y) ↔ g y < x^2/2) ∧
    (planeScore p g (x,y) = 0 ↔ x^2/2 = g y) := by
  simp only [planeScore]
  rcases lt_trichotomy (|y|) p with hy|hy|hy
  · rw [max_eq_left (sub_nonpos.mpr hy.le),add_zero]
    have hr : 0 < 2*g y := mul_pos two_pos ((pos y).mpr hy)
    have hl : 0 < 2*g (-y) := mul_pos two_pos ((pos _).mpr (by rwa [abs_neg]))
    have hp := add_pos_of_nonneg_of_pos hx (Real.sqrt_pos.mpr hl)
    have he := add_pos_of_nonneg_of_pos hx (Real.sqrt_pos.mpr hr)
    have key : (x-Real.sqrt (2*g y))*(x+Real.sqrt (2*g y)) = 2*(x^2/2-g y) := by
      linarith only [Real.sq_sqrt hr.le]
    have aux₁ {u v : ℝ} (hv : 0 < v) : v*u < 0 ↔ u < 0 := by
      simpa only [mul_zero] using (show v*u < v*0 ↔ u < 0 from mul_lt_mul_iff_right₀ hv)
    have aux₂ {u v : ℝ} (hv : 0 < v) : 0 < v*u ↔ 0 < u := by
      simpa only [mul_zero] using (show v*0 < v*u ↔ 0 < u from mul_lt_mul_iff_right₀ hv)
    have aux₃ {u v : ℝ} (hv : 0 < v) : u*v < 0 ↔ u < 0 := by
      rw [mul_comm,aux₁ hv]
    have aux₄ {u v : ℝ} (hv : 0 < v) : 0 < u*v ↔ 0 < u := by
      rw [mul_comm,aux₂ hv]
    rw [aux₁ hp,aux₂ hp,
      mul_eq_zero,or_iff_right hp.ne']
    rw [← aux₃ he,← aux₄ he,
      ← (show (x-Real.sqrt (2*g y))*(x+Real.sqrt (2*g y)) = 0 ↔
        x-Real.sqrt (2*g y) = 0 by rw [mul_eq_zero,or_iff_left he.ne']),key]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h <;> linarith
  · have hr := (zero y).mpr hy
    have hl := (zero (-y)).mpr (by rwa [abs_neg])
    rw [hr,hl,hy,sub_self]
    simp only [mul_zero,Real.sqrt_zero,sub_zero,add_zero,max_self]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h <;> linarith
  have hr := (neg y).mpr hy
  have hl := (neg (-y)).mpr (by rwa [abs_neg])
  rw [max_eq_right (sub_nonneg.mpr hy.le),Real.sqrt_eq_zero_of_nonpos
    (show 2*g y ≤ 0 by linarith),Real.sqrt_eq_zero_of_nonpos (show 2*g (-y) ≤ 0 by linarith)]
  simp only [add_zero,sub_zero]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h <;> linarith [sq_nonneg x]

end Rotor.DGlobal
end
