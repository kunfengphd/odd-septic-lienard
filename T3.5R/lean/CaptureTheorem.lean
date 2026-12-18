import CapturePhysical

/-! From the four-dimensional ODE with an arbitrary pair of measurable
bounded loads and a physical impulse, to all post-transient 150 ms windows.
The remaining numerical inputs are properties of the autonomous reference
profiles only (ReferenceA and ReferenceB). -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap

variable {s t r a b c B v : ℝ} {x p w y f g P : ℝ → ℝ}

structure Physical (a b c : ℝ) (f g : ℝ → ℝ) (v : ℝ) (x p w y : ℝ → ℝ) : Prop where
  hx : x 0 = 0
  hp : p 0 = v
  hw : w 0 = 0
  hy : y 0 = 0
  sol : ∀ t ≥ 0, System a b c x p w y f g 0 t

theorem has_physical (box : Box a b c) (hf : Load f) (hg : Load g) (v : ℝ) :
    ∃ x p w y, Physical a b c f g v x p w y := by
  obtain ⟨x,p,w,y,hx,hp,hw,hy,h⟩ := global_kick box hf hg v
  exact ⟨x,p,w,y,hx,hp,hw,hy,h⟩

theorem Physical.run (h : Physical a b c f g v x p w y) (par : Calibration a b c B)
    (out : ∃ P r, Outer B P r) (hk : 2*Real.pi*|v| ≤ 12.05) : Run a b c B x p w y f g := by
  obtain ⟨P,r,H⟩ := out
  exact ⟨par,h.hx,h.hw,h.hy,h.sol,fun t ht =>
    (h.sol t ht).enclosed par H h.hx h.hw h.hy (by rw [h.hp]; exact hk)⟩

def Response (a b c : ℝ) (f g : ℝ → ℝ) (v : ℝ) (Q : ℝ → Prop) : Prop :=
  (∃ x p w y, Physical a b c f g v x p w y) ∧
  ∀ x p w y, Physical a b c f g v x p w y →
    (∀ t ≥ 0, |x t| < 2.2 ∧ |p t| < 3 ∧ auxE (w t) (y t) ≤ 0.0784) ∧
    ∀ s ≥ 5, Q (peak150 x s)

theorem response_of_run (par : Calibration a b c B) (out : ∃ P r, Outer B P r)
    (hf : Load f) (hg : Load g) (hk : 2*Real.pi*|v| ≤ 12.05) {Q : ℝ → Prop}
    (result : ∀ x p w y, Run a b c B x p w y f g → p 0 = v → ∀ s ≥ 5, Q (peak150 x s)) :
    Response a b c f g v Q := by
  refine ⟨has_physical par.box hf hg v,?_⟩
  intro x p w y h
  have R := h.run par out hk
  exact ⟨fun t ht => ⟨(R.bounds t ht).1,(R.bounds t ht).2,R.aux ht⟩,result x p w y R h.hp⟩

theorem model_A_11 (H : ReferenceA) (par : Calibration a b c 10.954931640625)
    (hf : Load f) (hg : Load g) (hk : Shock v 11) :
    Response a b c f g v (fun m => m ≤ 10) := by
  apply response_of_run par H.outer hf hg (by linarith [abs_le.mp hk])
  intro x p w y R hp
  exact R.low_A H (by rw [hp]; exact hk)

theorem model_A_12 (H : ReferenceA) (par : Calibration a b c 10.954931640625)
    (hf : Load f) (hg : Load g) (hk : Shock v 12) :
    Response a b c f g v (fun m => 42 ≤ m ∧ m ≤ 44) := by
  apply response_of_run par H.outer hf hg (by linarith [abs_le.mp hk])
  intro x p w y R hp
  exact R.high_A H (by rw [hp]; exact hk)

/-- In model B the entire intervening band is covered, including the gap
between the two experimental tolerances. -/
theorem model_B_band (H : ReferenceB) (par : Calibration a b c 12)
    (hf : Load f) (hg : Load g) (hk : 2*Real.pi*|v| ∈ Icc 10.95 12.05) :
    Response a b c f g v (fun m => m ≤ 10) := by
  apply response_of_run par H.outer hf hg hk.2
  intro x p w y R hp
  exact R.low_B H (by rw [hp]; exact hk.1) (by rw [hp]; exact hk.2)

theorem model_B (H : ReferenceB) (par : Calibration a b c 12)
    (hf : Load f) (hg : Load g) (hk : Shock v 11 ∨ Shock v 12) :
    Response a b c f g v (fun m => m ≤ 10) := by
  apply model_B_band H par hf hg
  rcases hk with h | h <;> constructor <;> linarith [abs_le.mp h]

end Rotor.Trap
end
