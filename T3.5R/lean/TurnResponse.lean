import TurnBalance
import TurnConvex

/-! Freeze the geometry at the nominal strength E, and evaluate at
other positive strengths tE. Convex secants control the derivative
without differentiating a little-o remainder. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

structure Response (F : Branch) (γ : ℝ → ℝ → ℝ) : Prop where
  sweep : ∀ᶠ E in atTop, Nonempty (Sweep (γ E)) ∧ DifferentiableAt ℝ (γ E) E
  sample : ∀ t > 0, ∃ H : Branch, H.κ = F.κ ∧
    ∀ᶠ E in atTop, H.axis (t*E) = γ E (t*E) ∧ H.extremum (t*E) = F.extremum E

def trace (F : Branch) (γ : ℝ → ℝ → ℝ) (E t : ℝ) :=
  E^((1:ℝ)/3)*(γ E (t*E) - t*E*F.extremum E)

variable {F : Branch} {γ : ℝ → ℝ → ℝ} {E L : ℝ}

theorem convex_trace (h : ConvexOn ℝ (Ioi 0) (γ E)) (hE : 0 < E) (F : Branch) :
    ConvexOn ℝ (Ioi 0) (trace F γ E) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have ht := h.2 (show x*E ∈ Ioi (0:ℝ) from mul_pos hx hE)
    (show y*E ∈ Ioi (0:ℝ) from mul_pos hy hE) ha hb hab
  simp only [smul_eq_mul] at ht ⊢
  simp only [trace,show (a*x+b*y)*E = a*(x*E)+b*(y*E) by ring]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E^((1:ℝ)/3))]

theorem d_trace (h : DifferentiableAt ℝ (γ E) E) (hE : 0 < E) (F : Branch) :
    HasDerivAt (trace F γ E) (E^((4:ℝ)/3)*(deriv (γ E) E - F.extremum E)) 1 := by
  have h₁ := (hasDerivAt_id' (1:ℝ)).mul_const E
  have h₂ : HasDerivAt (γ E) (deriv (γ E) E) (1*E) := by rw [one_mul]; exact h.hasDerivAt
  convert! (((h₂.comp 1 h₁).sub (h₁.mul_const (F.extremum E))).const_mul
    (E^((1:ℝ)/3))) using 1
  rw [show (4:ℝ)/3 = 1/3+1 by norm_num,Real.rpow_add hE,Real.rpow_one]
  ring

theorem Response.pointwise (h : Response F γ) (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun E => trace F γ E t) atTop (𝓝 (L*F.factor*t^(-(1:ℝ)/3))) := by
  obtain ⟨H,hk,he⟩ := h.sample t ht
  have hs : Tendsto (fun x : ℝ => x^((1:ℝ)/3)*(H.axis x - x*H.extremum x)) atTop
      (𝓝 (L*F.factor)) := by
    rw [show F.factor = H.factor by rw [Branch.factor,Branch.factor,hk]]
    exact H.data.expansion u
  have h₁ : Tendsto (fun E : ℝ => t*E) atTop atTop := tendsto_id.const_mul_atTop ht
  apply ((hs.comp h₁).mul_const _).congr'
  filter_upwards [he,eventually_gt_atTop 0] with E hE hp
  simp only [Function.comp_apply,hE.1,hE.2,Real.mul_rpow ht.le hp.le,trace,
    neg_div,Real.rpow_neg ht.le]
  have ht' := Real.rpow_pos_of_pos ht ((1:ℝ)/3)
  field_simp

theorem Response.derivative (h : Response F γ)
    (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L)) :
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(deriv (γ E) E - F.extremum E))
      atTop (𝓝 (-(L*F.factor)/3)) := by
  apply secants (W := trace F γ) (f := fun t => L*F.factor*t^(-(1:ℝ)/3)) (h.pointwise u)
  · filter_upwards [h.sweep,eventually_gt_atTop 0] with E hs hp
    obtain ⟨⟨s⟩,hd⟩ := hs
    exact ⟨convex_trace s.convex hp F,d_trace hd hp F⟩
  convert! (Real.hasDerivAt_rpow_const (x := 1) (p := -(1:ℝ)/3)
    (Or.inl one_ne_zero)).const_mul (L*F.factor) using 1
  rw [Real.one_rpow]
  ring

end Rotor.Turn
end
