import Sector

/-! Conversion of the two *entry* enclosures into two strict signs.
The ball enclosures for the entries still have to be supplied externally. -/
open Set
noncomputable section
namespace Septic.Sector
open Fold Fold.Gauss

def LowEntries (p : ℝ) : Prop :=
  let F := normHeight p 8
  0 ≤ second F 1 0 ∧ second F 1 0 ≤ 0.419 ∧
  0.401 ≤ mixed F ∧ second F 0 1 ≤ 0.371

def HighEntries (p : ℝ) : Prop :=
  let F := normHeight p 28
  0.3966 ≤ second F 1 0 ∧ 0 ≤ mixed F ∧
  mixed F ≤ 0.3987 ∧ 0.4013 ≤ second F 0 1

theorem cover {p : ℝ} (hp : p ∈ Ioc (0:ℝ) (1/1000000)) :
    ∃ i : ℕ, i < 20 ∧ p ∈ Icc ((i:ℝ)/20000000) (((i:ℝ)+1)/20000000) := by
  let j := ⌈20000000*p⌉₊
  have hlow : 20000000*p ≤ (j:ℝ) := Nat.le_ceil _
  have hup : (j:ℝ) < 20000000*p+1 := Nat.ceil_lt_add_one (by linarith [hp.1])
  have h20 : j < 21 := by
    have h : (j:ℝ) < 21 := by linarith only [hup,hp.2]
    exact_mod_cast h
  cases he : j with
  | zero =>
    rw [he, Nat.cast_zero] at hlow
    linarith only [hp.1,hlow]
  | succ i =>
    rw [he,Nat.cast_succ] at hlow hup
    rw [he] at h20
    exact ⟨i,Nat.lt_of_succ_lt_succ h20,
      by linarith only [hup],by linarith only [hlow]⟩

theorem low_sign {p : ℝ} (h : LowEntries p) : detH (normHeight p 8) < -5/1000 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h1 := mul_le_mul_of_nonneg_left hd ha
  have h2 := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 0.371 by norm_num)
  have h3 := mul_self_le_mul_self (by norm_num) hc
  unfold detH
  linarith only [h1,h2,h3]

theorem high_sign {p : ℝ} (h : HighEntries p) :
    39/100 < second (normHeight p 28) 1 0 ∧
    1/10000 < detH (normHeight p 28) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h1 := mul_le_mul_of_nonneg_left hd ((show (0:ℝ) ≤ 0.3966 by norm_num).trans ha)
  have h2 := mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ 0.4013 by norm_num)
  have h3 := mul_self_le_mul_self hb hc
  unfold detH
  constructor
  · linarith only [ha]
  · linarith only [h1,h2,h3]

theorem pieces_to_boxes (low : ∀ p ∈ Ioc (0:ℝ) (1/1000000), LowEntries p)
    (high : ∀ i : ℕ, i < 20 → ∀ p ∈ Icc ((i:ℝ)/20000000) (((i:ℝ)+1)/20000000),
      0 < p → HighEntries p) : Boxes := by
  intro p hp
  obtain ⟨i,hi,he⟩ := cover hp
  exact ⟨low_sign (low p hp), high_sign (high i hi p he hp.1)⟩

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The last theorem, with all remaining geometric and numerical inputs explicit. -/
theorem certified_sector {a b : ℝ}
    (ha : 0 < a) (hb : b < 0) (hp : -b/a^2 ≤ 1/1000000)
    (low : ∀ p ∈ Ioc (0:ℝ) (1/1000000), LowEntries p)
    (high : ∀ i : ℕ, i < 20 → ∀ p ∈ Icc ((i:ℝ)/20000000) (((i:ℝ)+1)/20000000),
      0 < p → HighEntries p)
    (h : Data V W (-b/a^2))
    (hq : ∀ η, 0 < η → HasQuadraticSecond (normHeight (-b/a^2) η))
    (hk : AnalyticOnNhd ℝ (physicalK a b) (Ioi 0)) :
    StrictConvexH (normHeight (-b/a^2) 28) ∧
    (∃ x ∈ Ioo (8/(b^2/a)) (28/(b^2/a)), Rises (physicalK a b) x) ∧
    (∃ y > 28/(b^2/a), Rises (fun ε => -physicalK a b ε) y) :=
  switch_on_sector ha hb hp (pieces_to_boxes low high) h hq hk

end Septic.Sector
end
