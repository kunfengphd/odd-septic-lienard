import BasinUp

/-! A common periodic orbit with two oriented starting points.
For each orientation two positive times bracket the next crossing. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

theorem cycle_window {μ : Model} {p : ℝ} (hp : p ∈ returnZeros μ) :
    ∃ Γ, Orbit μ Γ ∧ (0,p) ∈ Γ ∧ ∀ q : ℝ, |q| = p →
      ∃ (X Y : ℝ → ℝ) (a b : ℝ),
        (∀ t ≥ 0, SolvesAt μ X Y t) ∧ X 0 = 0 ∧ Y 0 = q ∧
        (∀ t ≥ 0, (X t,Y t) ∈ Γ) ∧ 0 < a ∧ a < b ∧ X a * X b < 0 := by
  obtain ⟨Γ,hΓ,hpΓ,_,_,X,Y,l,P,hP,hX,hY,h,he,hy,hpos,hneg,hzeros⟩ :=
    (zero_iff_matched.mp hp).close_details
  have hx : X l = 0 := (hzeros l).mpr ⟨0,by simp⟩
  let a := P/2
  let b := 3*P/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < b := by dsimp [a,b]; linarith
  have h₁ : 0 < X (a+l) := hpos _ (by dsimp [a]; constructor <;> linarith)
  have h₂ : X (b+l) < 0 := hneg _ (by dsimp [b]; constructor <;> linarith)
  have h₃ := mul_neg_of_pos_of_neg h₁ h₂
  refine ⟨Γ,hΓ,hpΓ,?_⟩
  intro q hq
  rcases le_total 0 q with h₀|h₀
  · rw [abs_of_nonneg h₀] at hq
    refine ⟨fun t => X (t+l),fun t => Y (t+l),a,b,fun t _ => (h (t+l)).shift,
      by simpa using hx,by simpa [hq] using hy,?_,ha,hb,h₃⟩
    intro t _
    rw [he]
    exact ⟨t+l,rfl⟩
  rw [abs_of_nonpos h₀] at hq
  refine ⟨fun t => -X (t+l),fun t => -Y (t+l),a,b,fun t _ => ((h (t+l)).shift).central,
    by simp [hx],by simp [hy,← hq],?_,ha,hb,by simpa only [neg_mul_neg] using h₃⟩
  intro t _
  rw [he]
  exact ⟨t+l+P,Prod.ext (hX _) (hY _)⟩

end Rotor.DGlobal
end
