import TurnEndpoint
import Mathlib.Analysis.Calculus.DSlope

/-! Two branches of a neutral orbit. The signed extremal balance
transfers the two endpoint corrections to the fold parameter. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

structure Branch where
  X : ℝ → ℝ → ℝ
  g : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  δ : ℝ
  m : ℝ
  M : ℝ
  A : ℝ
  D : ℝ
  q : ℝ
  κ : ℝ
  R : ℝ
  data : Transit X g P a b δ m M A D q κ R

def Branch.axis (F : Branch) (E : ℝ) := F.X E (F.b E)
def Branch.extremum (F : Branch) (E : ℝ) := F.P E (F.b E)
def Branch.factor (F : Branch) := F.κ ^ (-(1:ℝ)/3)

variable {F H : Branch} {L c₀ σ : ℝ} {C S : ℝ → ℝ}

theorem displacement (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L))
    (hc : ∀ᶠ E in atTop, F.axis E = H.axis E ∧ F.extremum E - H.extremum E = S (C E)) :
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*S (C E)) atTop (𝓝 (L*(H.factor-F.factor))) := by
  have hh : Tendsto (fun E => E^((1:ℝ)/3)*(H.axis E-E*H.extremum E))
      atTop (𝓝 (L*H.factor)) := H.data.expansion u
  have hf : Tendsto (fun E => E^((1:ℝ)/3)*(F.axis E-E*F.extremum E))
      atTop (𝓝 (L*F.factor)) := F.data.expansion u
  rw [mul_sub]
  apply (hh.sub hf).congr'
  filter_upwards [hc,eventually_gt_atTop 0] with E h hE
  rw [← h.2,h.1,show (4:ℝ)/3 = 1/3 + 1 by norm_num,Real.rpow_add hE,Real.rpow_one]
  ring

theorem inversion (hC : Tendsto C atTop (𝓝 c₀))
    (hS : S c₀ = 0) (hd : HasDerivAt S σ c₀) (hp : 0 < σ)
    (ht : Tendsto (fun E : ℝ => E^((4:ℝ)/3)*S (C E)) atTop (𝓝 L)) :
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(C E-c₀)) atTop (𝓝 (L/σ)) := by
  have hs : Tendsto (fun E => dslope S c₀ (C E)) atTop (𝓝 σ) := by
    have h := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hC
    rwa [dslope_same,hd.deriv] at h
  apply (ht.div hs hp.ne').congr'
  filter_upwards [hs.eventually (lt_mem_nhds hp)] with E he
  have hy : 0 < dslope S c₀ (C E) := he
  have h := sub_smul_dslope_of_zero hS (C E)
  rw [smul_eq_mul] at h
  rw [Pi.div_apply,← h,← mul_assoc,mul_div_cancel_right₀ _ hy.ne']

theorem leading : ∃ L > 0, ∀ (F H : Branch) (C S : ℝ → ℝ) (c₀ σ : ℝ),
    Tendsto C atTop (𝓝 c₀) → S c₀ = 0 → HasDerivAt S σ c₀ → 0 < σ →
    (∀ᶠ E in atTop, F.axis E = H.axis E ∧ F.extremum E - H.extremum E = S (C E)) →
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(C E-c₀)) atTop
      (𝓝 (-(L*(F.factor-H.factor)/σ))) := by
  obtain ⟨L,hL,u⟩ := universal
  refine ⟨L,hL,fun F H C S c₀ σ hC hS hd hp hc => ?_⟩
  rw [show -(L*(F.factor-H.factor)/σ) = L*(H.factor-F.factor)/σ by ring]
  exact inversion hC hS hd hp (displacement u hc)

end Rotor.Turn
end
