import BasinUpGeometry
import Mathlib.Topology.Connected.PathConnected

/-! The sign partition is geometric: both sides are path-connected.
Inside we join points to the vertical axis. Outside we pass around
the orbit through the horizontal line one unit above its top point. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {Γ A : Set (ℝ × ℝ)} {p x y a b : ℝ} {g : ℝ → ℝ}

theorem horizontal (hab : a ≤ b) (h : ∀ z ∈ Icc a b, (z,y) ∈ A) :
    JoinedIn A (a,y) (b,y) := by
  apply JoinedIn.ofLine (f := fun i : ℝ => (a+i*(b-a),y))
    (by fun_prop) (by simp) (by simp)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ht₀,ht₁⟩ : t ∈ Icc 0 1 := ht
  apply h
  constructor <;> nlinarith

theorem vertical (h : ∀ z : ℝ, (x,z) ∈ A) : JoinedIn A (x,a) (x,b) := by
  apply JoinedIn.ofLine (f := fun i : ℝ => (x,a+i*(b-a)))
    (by fun_prop) (by simp) (by simp)
  rintro _ ⟨t,_,rfl⟩
  exact h _

theorem Barrier.axis_inside (br : Barrier μ p Γ g) {y : ℝ} (hy : |y| < p) :
    JoinedIn {z | planeScore p g z < 0} (0,0) (0,y) := by
  apply JoinedIn.ofLine (f := fun i : ℝ => (0,i*y))
    (by fun_prop) (by simp) (by simp)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ht₀,ht₁⟩ : t ∈ Icc 0 1 := ht
  apply (br.sign le_rfl _).1.mpr
  rw [zero_pow (by decide : 2 ≠ 0),zero_div,br.inside,abs_mul,abs_of_nonneg ht₀]
  exact (mul_le_of_le_one_left (abs_nonneg y) ht₁).trans_lt hy

theorem Barrier.inside_path (br : Barrier μ p Γ g) :
    IsPathConnected {z | planeScore p g z < 0} := by
  refine ⟨(0,0),br.origin,?_⟩
  rintro ⟨x,y⟩ hz
  change planeScore p g (x,y) < 0 at hz
  rcases le_total 0 x with hx|hx
  · have he := (br.sign hx y).1.mp hz
    have hy := (br.inside y).mp (by linarith [sq_nonneg x])
    apply (br.axis_inside hy).trans
    apply horizontal hx
    rintro z ⟨hz₀,hz₁⟩
    apply (br.sign hz₀ y).1.mpr
    nlinarith
  rw [← plane_reflect] at hz
  have he := (br.sign (neg_nonneg.mpr hx) (-y)).1.mp hz
  have hy := (br.inside (-y)).mp (by linarith [sq_nonneg (-x)])
  rw [abs_neg] at hy
  apply (br.axis_inside hy).trans
  apply JoinedIn.symm
  apply horizontal hx
  rintro z ⟨hz₀,hz₁⟩
  change planeScore p g (z,y) < 0
  rw [← plane_reflect]
  apply (br.sign (neg_nonneg.mpr hz₁) _).1.mpr
  nlinarith

theorem Barrier.above (br : Barrier μ p Γ g) (x : ℝ) : 0 < planeScore p g (x,p+1) := by
  rcases le_total 0 x with hx|hx
  · apply (br.sign hx _).2.1.mpr
    exact ((br.outside _).mpr (by linarith [le_abs_self (p+1)])).trans_le (by positivity)
  rw [← plane_reflect]
  apply (br.sign (neg_nonneg.mpr hx) _).2.1.mpr
  exact ((br.outside _).mpr (by rw [abs_neg]; linarith [le_abs_self (p+1)])).trans_le
    (by positivity)

theorem Barrier.outside_path (br : Barrier μ p Γ g) :
    IsPathConnected {z | 0 < planeScore p g z} := by
  obtain ⟨R,hR,hr⟩ := br.box
  refine ⟨(0,p+1),br.above 0,?_⟩
  rintro ⟨x,y⟩ hz
  change 0 < planeScore p g (x,y) at hz
  let U := max R |x|
  have hu : R ≤ U := le_max_left _ _
  have hu' : |x| ≤ U := le_max_right _ _
  have hu₀ : 0 ≤ U := hR.le.trans hu
  have v (w : ℝ) (hw : |w| = U) (z : ℝ) : 0 < planeScore p g (w,z) := by
    by_contra! bad
    have hi := hr (w,z) bad
    simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,hw] at hi
    exact hu.not_gt hi.1
  rcases le_total 0 x with hx|hx
  · have he := (br.sign hx y).2.1.mp hz
    have he' : x ≤ U := (le_abs_self x).trans hu'
    apply (horizontal (A := {z | 0 < planeScore p g z}) hu₀
      (fun z _ => br.above z)).trans
    apply (vertical (A := {z | 0 < planeScore p g z}) (b := y)
      (v U (abs_of_nonneg hu₀))).trans
    apply JoinedIn.symm
    apply horizontal he'
    rintro z ⟨hz₀,_⟩
    apply (br.sign (hx.trans hz₀) _).2.1.mpr
    nlinarith
  rw [← plane_reflect] at hz
  have he := (br.sign (neg_nonneg.mpr hx) (-y)).2.1.mp hz
  have he' : -U ≤ x := (abs_le.mp hu').1
  apply (horizontal (A := {z | 0 < planeScore p g z}) (neg_nonpos.mpr hu₀)
    (fun z _ => br.above z)).symm.trans
  apply (vertical (A := {z | 0 < planeScore p g z}) (b := y)
    (v (-U) (by rw [abs_neg,abs_of_nonneg hu₀]))).trans
  apply horizontal he'
  rintro z ⟨_,hz₁⟩
  change 0 < planeScore p g (z,y)
  rw [← plane_reflect]
  apply (br.sign (neg_nonneg.mpr (hz₁.trans hx)) _).2.1.mpr
  nlinarith

end Rotor.DGlobal
end
