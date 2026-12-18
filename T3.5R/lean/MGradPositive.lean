import MGradFormula

/-! Transversality in every odd monomial direction at any live height.
No stationarity or zero-displacement assumption is needed. -/
open Set
noncomputable section
namespace Rotor.MGrad
open OddOrbit

variable {μ : Model} {t : ℝ}

theorem beam_turn (μ : Model) (t : ℝ) (j : ℕ) :
    det μ t 0 (X μ t j) (Y μ t j) 0 = 0 := by
  have h : X μ t j 0 = fun _ => Real.sqrt (2*t) := by
    funext w
    simp only [X,VarFlow.state_zero,root,VarFlow.peak,ray]
  rw [det,h]
  simp [Xp,Yp,AnalyticFlow.state_zero,z0,AnalyticFlow.peak,force]

theorem beam_transverse (hp : live μ t) (j : ℕ) :
    0 < deriv (fun w => VarFlow.energy (VarFlow.beam μ.tail j) ((w,knobs μ),t)) 0 := by
  rw [(beam_derivative hp j).deriv]
  let W := det μ t 0 (X μ t j) (Y μ t j)
  let x := fun s => (Xp μ s t)^(j+1)
  have hl (s : ℝ) (hs : s ∈ Icc (L μ t) (R μ t)) :
      HasDerivAt W (-drift μ t s * W s - μ.ε * (x s)^2) s := by
    have he : (x s)^2 = (Z μ t s)^j * Z μ t s := by
      unfold x Z
      rw [← pow_succ,← pow_mul,← pow_mul,Nat.mul_comm (j+1) 2]
    apply ((beam_family hp j).law hp s hs).congr_deriv
    rw [he]
    dsimp [W]
    ring
  have e := hp.excursion
  have h := OddRotate.split_sign (x := x) (f := fun s => -drift μ t s)
    e.left e.right μ.positive (fun s hs => pow_pos (e.positive _ hs) (j+1))
    (drift_cont hp).neg (beam_turn μ t j) hl
  exact sub_pos.mpr (h.2.trans h.1)

end Rotor.MGrad
end
