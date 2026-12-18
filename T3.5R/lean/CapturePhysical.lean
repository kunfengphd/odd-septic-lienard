import CaptureTransport

/-! Starting from the physical impulse. An impact magnitude is a speed in
millimetres per second. The sign of the initial velocity is arbitrary. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

variable {T l r a b c B d v : ℝ} {x p w y f g P : ℝ → ℝ} {n : ℤ}

def LowReference (B : ℝ) (n : ℤ) (d : ℝ) : Prop :=
  ∃ P l r, Up B P l r ∧ 100000000*r ≤ (n:ℝ) ∧ d < 2*Real.pi*P 0

def HighReference (B : ℝ) (n : ℤ) (d : ℝ) : Prop :=
  ∃ P l r, Down B P l r ∧ -(100000000*r) ≤ (n:ℝ) ∧ 2*Real.pi*P 0 < d

theorem Outer.low_B (H : Outer B P r) : LowReference B 220000000 12.5 := by
  exact ⟨P,-2.2,r,H.up,by norm_num; linarith [H.below],H.axis⟩

theorem impulse_min (hk : 10.95 ≤ 2*Real.pi*|v|) : 1 < |v| := by
  by_contra! bad
  have hp := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2*Real.pi by positivity)
  linarith [Real.pi_lt_four]

theorem Run.initial_low (h : Run a b c B x p w y f g)
    (ref : LowReference B n d) (ht : 35.2 ≤ T)
    (hk : 10.95 ≤ 2*Real.pi*|p 0|) (hk' : 2*Real.pi*|p 0| ≤ d) :
    ∃ t, t ≤ T ∧ Leg x p 0 t ∧ Ended x p t n := by
  obtain ⟨P,l,r,H,hr,hv⟩ := ref
  have h₁ := impulse_min hk
  have h₂ := physical_order hk' hv
  rcases le_total 0 (p 0) with hp|hp
  · rw [abs_of_nonneg hp] at h₁ h₂
    exact h.up_leg H le_rfl (by linarith) (Or.inr (by linarith))
      (by nlinarith [sq_nonneg (x 0)]) h.base.le (by linarith [H.left,h.base])
      (by rw [h.base]; exact h₂.le) hr
  rw [abs_of_nonpos hp] at h₁ h₂
  obtain ⟨t,hT,L,e⟩ := h.invert.up_leg (T := T) H le_rfl (by linarith)
    (Or.inr (by simp only [Pi.neg_apply]; linarith))
    (by simp only [Pi.neg_apply,neg_sq]; nlinarith [sq_nonneg (x 0)]) h.invert.base.le
    (by rw [h.invert.base]; linarith [H.left]) (by rw [h.invert.base]; exact h₂.le) hr
  exact ⟨t,hT,L.invert,e.invert⟩

theorem Run.initial_high (h : Run a b c B x p w y f g)
    (ref : HighReference B n 11.9) (ht : 35.2 ≤ T)
    (hk : 11.95 ≤ 2*Real.pi*|p 0|) :
    ∃ t, t ≤ T ∧ Leg x p 0 t ∧ Large x p t n := by
  obtain ⟨P,l,r,H,hr,hv⟩ := ref
  have h₁ := impulse_min ((by norm_num : (10.95:ℝ) ≤ 11.95).trans hk)
  have h₂ : P 0 < |p 0| := lt_of_mul_lt_mul_left
    (show 2*Real.pi*P 0 < 2*Real.pi*|p 0| by linarith) (by positivity)
  rcases le_total 0 (p 0) with hp|hp
  · rw [abs_of_nonneg hp] at h₁ h₂
    obtain ⟨t,hT,L,_,e⟩ := h.down_leg (T := T) H le_rfl (by linarith) (Or.inr (by linarith))
      (by nlinarith [sq_nonneg (x 0)]) (Or.inr ⟨h.base,h₂.le⟩) hr
    exact ⟨t,hT,L,e⟩
  rw [abs_of_nonpos hp] at h₁ h₂
  obtain ⟨t,hT,L,_,e⟩ := h.invert.down_leg (T := T) H le_rfl (by linarith)
    (Or.inr (by simp only [Pi.neg_apply]; linarith))
    (by simp only [Pi.neg_apply,neg_sq]; nlinarith [sq_nonneg (x 0)])
    (Or.inr ⟨h.invert.base,h₂.le⟩) hr
  exact ⟨t,hT,L.invert,e.invert⟩

/-- These data concern only the autonomous corner ODEs, and are independent
of the two-mode initial conditions, uncertainty and forcing. -/
structure ReferenceA : Prop where
  outer : ∃ P r, Outer 10.954931640625 P r
  low : LowReference 10.954931640625 175800000 11.05
  high : HighReference 10.954931640625 (-188000000) 11.9
  lowSteps : ∀ row ∈ smallA40.steps, UpperRow 10.954931640625 row
  highSteps : ∀ row ∈ lowerA40.steps, LowerRow 10.954931640625 row
  hold : LowerRow 10.954931640625 lowerA40.hold

structure ReferenceB : Prop where
  outer : ∃ P r, Outer 12 P r
  lowSteps : ∀ row ∈ smallB40.steps, UpperRow 12 row

def Shock (v d : ℝ) := |2*Real.pi*|v|-d| ≤ 0.05

theorem Run.low_A (h : Run a b c 10.954931640625 x p w y f g)
    (H : ReferenceA) (hk : Shock (p 0) 11) (s : ℝ) (hs : 5 ≤ s) :
    peak150 x s ≤ 10 := by
  let T := (s+0.15)*(100*Real.pi)
  have ht : 35.2 ≤ T := by
    dsimp [T]
    linarith [(window_times hs).1,Real.pi_pos]
  have hv := abs_le.mp hk
  exact low_A_peak150 h.par.box (h.law T (by linarith)) h.hw h.hy
    (h.initial_low H.low ht (by linarith) (by linarith))
    (fun row hr => h.compare_up (H.lowSteps row hr)) hs le_rfl

theorem Run.high_A (h : Run a b c 10.954931640625 x p w y f g)
    (H : ReferenceA) (hk : Shock (p 0) 12) (s : ℝ) (hs : 5 ≤ s) :
    42 ≤ peak150 x s ∧ peak150 x s ≤ 44 := by
  let T := (s+0.15)*(100*Real.pi)+35.2
  have ht : 35.2 ≤ T := by
    dsimp [T]
    linarith [(window_times hs).1,Real.pi_pos]
  have hv := abs_le.mp hk
  exact high_A_peak150 h.par.box (h.law T (by linarith)) h.hw h.hy
    (h.initial_high H.high ht (by linarith))
    (fun row hr => h.compare_down (H.highSteps row hr)) (h.compare_down H.hold) hs le_rfl

theorem Run.low_B (h : Run a b c 12 x p w y f g)
    (H : ReferenceB) (hk : 10.95 ≤ 2*Real.pi*|p 0|) (hk' : 2*Real.pi*|p 0| ≤ 12.05)
    (s : ℝ) (hs : 5 ≤ s) : peak150 x s ≤ 10 := by
  let T := (s+0.15)*(100*Real.pi)
  have ht : 35.2 ≤ T := by
    dsimp [T]
    linarith [(window_times hs).1,Real.pi_pos]
  obtain ⟨P,r,H₀⟩ := H.outer
  exact low_B_peak150 h.par.box (h.law T (by linarith)) h.hw h.hy
    (h.initial_low H₀.low_B ht hk (by linarith))
    (fun row hr => h.compare_up (H.lowSteps row hr)) hs le_rfl

end Rotor.Trap
end
