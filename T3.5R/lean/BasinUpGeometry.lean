import BasinUpScore
import BasinBarrier

/-! The zero set is precisely the periodic orbit. Both the negative
region and its boundary lie in one bounded square. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {Γ : Set (ℝ × ℝ)} {p x y : ℝ} {g : ℝ → ℝ}

theorem Barrier.sign (br : Barrier μ p Γ g) (hx : 0 ≤ x) (y : ℝ) :
    (planeScore p g (x,y) < 0 ↔ x^2/2 < g y) ∧
    (0 < planeScore p g (x,y) ↔ g y < x^2/2) ∧
    (planeScore p g (x,y) = 0 ↔ x^2/2 = g y) :=
  right_score br.inside br.outside br.zero hx y

theorem Barrier.origin (br : Barrier μ p Γ g) : planeScore p g (0,0) < 0 := by
  apply (br.sign le_rfl _).1.mpr
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_div] using
    (br.inside 0).mpr (by simpa using br.radius)

theorem Barrier.wall (br : Barrier μ p Γ g) (z : ℝ × ℝ) :
    planeScore p g z = 0 ↔ z ∈ Γ := by
  obtain ⟨x,y⟩ := z
  rcases le_total 0 x with hx|hx
  · exact (br.sign hx y).2.2.trans (br.graph x hx y).symm
  rw [← plane_reflect,br.symmetric]
  exact (br.sign (neg_nonneg.mpr hx) (-y)).2.2.trans
    (br.graph (-x) (neg_nonneg.mpr hx) (-y)).symm

theorem Barrier.width (br : Barrier μ p Γ g) :
    ∃ R > p, ∀ y : ℝ, g y < R^2/2 := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-p) p)
    ⟨0,by constructor <;> linarith [br.radius]⟩ br.cont.continuousOn
  let R := |g z| + p + 1
  have hp : p < R := by unfold R; linarith [abs_nonneg (g z)]
  refine ⟨R,hp,?_⟩
  intro y
  rcases le_or_gt (|y|) p with hy|hy
  · have hg : g y ≤ g z := hz (abs_le.mp hy)
    have h₀ : g z < R-1 := by unfold R; linarith [le_abs_self (g z),br.radius]
    linarith only [hg,h₀,sq_nonneg (R-1)]
  exact ((br.outside y).mpr hy).trans_le (by positivity)

theorem Barrier.box (br : Barrier μ p Γ g) :
    ∃ R > 0, ∀ z, planeScore p g z ≤ 0 → ‖z‖ < R := by
  obtain ⟨R,hr,hw⟩ := br.width
  have hr' := br.radius.trans hr
  have aux (x y : ℝ) (hx : 0 ≤ x) (he : planeScore p g (x,y) ≤ 0) :
      |x| < R ∧ |y| < R := by
    have hxy : x^2/2 ≤ g y := le_of_not_gt fun hv =>
      he.not_gt ((br.sign hx y).2.1.mpr hv)
    have hy : |y| ≤ p := le_of_not_gt fun hv => by
      linarith [(br.outside y).mpr hv,sq_nonneg x]
    exact ⟨by rw [abs_of_nonneg hx]; nlinarith [hw y],hy.trans_lt hr⟩
  refine ⟨R,hr',?_⟩
  rintro ⟨x,y⟩ he
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  rcases le_total 0 x with hx|hx
  · exact aux _ _ hx he
  rw [← plane_reflect] at he
  simpa only [abs_neg] using aux _ _ (neg_nonneg.mpr hx) he

end Rotor.DGlobal
end
