import WLeadCompactLaw
import WLeadDriftBranches

/-! A single centered family for the compact interval, including the
quintic end at p=0. No nonzero leading coefficient is required. -/
open Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Drift.Compact
open WLead

def lawC (p : ℝ) : WLead.Law := fun q => (q.1,p,a p,b p,q.2)
def polyC (p v : ℝ) := cubic p (a p) (b p) v

theorem averaged (p z : ℝ) : polyC p (c p) z = 35/64*(z-1)^2*(p*z+1-p) := by
  unfold polyC cubic a b c
  ring

theorem curvature (p : ℝ) : deriv (deriv (polyC p (c p))) 1 = 35/32 := by
  rw [polyC,cubic_dd]
  unfold a
  ring

theorem centerC (p : ℝ) : Center (lawC p) (polyC p) (c p) 1 := by
  refine ⟨by unfold lawC;fun_prop,fun _ => rfl,fun _ _ => rfl,zero_lt_one,?_⟩
  constructor
  · rw [averaged]; ring
  · rw [polyC,cubic_d]
    unfold a b
    ring
  · exact (curvature p).trans_ne (by norm_num)
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

theorem branchC (p : ℝ) :
    ∃ B Z : ℝ → ℝ, Track (lawC p) (c p) 1 B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η :=
  mirrored (centerC p) (fun _ _ => ⟨rfl,rfl⟩)

theorem slopeC (p : ℝ) : deriv (fun v => surface (lawC p) ((0,v),1)) (c p) = 1 :=
  partial_c p (a p) (b p) (c p)

theorem cubic_extension {p : ℝ} (hp : p ≠ 0) :
    C p = p^3 * Seventh.C ((p-1)/p) := by
  unfold C Seventh.C
  field_simp
  ring

theorem quintic_end (x : ℝ) : F 0 x = (7/8) * Fifth.F x := by
  unfold F Fifth.F a b c
  ring

theorem endpoint_value : C 0 = (7/8)^3 * Fifth.C := by norm_num [C,Fifth.C]

theorem negative {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    C p ≤ -(343/301989888)*41 := by
  have h₁ := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have h₂ := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp.2)
  unfold C
  nlinarith [hp.2]

end Rotor.Drift.Compact
end
