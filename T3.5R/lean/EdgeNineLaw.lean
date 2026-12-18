import EdgeNine
import EdgeTheorem

/-! Rays in the (A,b) plane. Below the limiting coefficient a full
fold diagram persists. Above it there is no cycle for any c>0.
The critical ray itself is deliberately excluded from this comparison. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Ninth
open DGlobal OddOrbit OddRotate

variable {ε γ A : ℝ} {he : 0 < ε} {f B : ℝ → ℝ}

def slice (γ A : ℝ) := γ * A^((3:ℝ)/2)

def Active (he : 0 < ε) (A γ : ℝ) :=
  ∃! C, Diagram (fun c => system he (-A) (slice γ A) c) C ∧
    boundAt (HC (system he (-A) (slice γ A) 0)) C

def Inactive (he : 0 < ε) (A γ : ℝ) :=
  ∀ c > 0, noneAt (system he (-A) (slice γ A) c)

theorem inactive_universal (he : 0 < ε) (hA : 0 < A) (hγ : 2/(3*Real.sqrt 3) ≤ γ) :
    Inactive he A γ := by
  obtain ⟨B,hB,_⟩ := explicit_bound he hA 0 0
  exact hB.1.inactive (slice γ A) (hB.2.2.le.trans
    (mul_le_mul_of_nonneg_right hγ (by positivity)))

theorem active_universal (he : 0 < ε) (hA : 0 < A) (hγ : γ ≤ 0) : Active he A γ := by
  obtain ⟨B,hB,_⟩ := explicit_bound he hA 0 0
  exact hB.1.active (slice γ A)
    ((mul_nonpos_of_nonpos_of_nonneg hγ (by positivity)).trans_lt hB.2.1)

theorem root_limit : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Real.sqrt_pos.mpr hx

theorem value_limit (h : Edge.Data 2 1 f B) :
    Tendsto (fun A => B (-A)/A^((3:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  apply (h.analytic.continuousAt.continuousWithinAt.tendsto.comp root_limit).congr'
  filter_upwards [root_limit.eventually h.left,self_mem_nhdsWithin] with A he (hA : 0 < A)
  rw [one_mul,Real.sq_sqrt hA.le,one_mul] at he
  rw [he,cubed hA.le]
  simp only [Function.comp_apply]
  field_simp

theorem derivative_limit (h : Edge.Data 2 1 f B) :
    Tendsto (fun A => deriv B (-A)/Real.sqrt A) (𝓝[>] (0:ℝ)) (𝓝 (-(3/2)*f 0)) := by
  have hh := h.slope_analytic.continuousAt.continuousWithinAt.tendsto.comp root_limit
  rw [show Edge.slope 2 f 0 = -(3/2)*f 0 by norm_num [Edge.slope]; ring] at hh
  apply hh.congr'
  filter_upwards [root_limit.eventually h.response_left,self_mem_nhdsWithin] with A he (hA : 0 < A)
  rw [one_mul,Real.sq_sqrt hA.le] at he
  rw [he,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hA).ne']
  rfl

theorem ray_classification (he : 0 < ε)
    (hF : ∀ᶠ A in 𝓝[>] (0:ℝ), Frontier (system he (-A) 0 0) (B (-A)))
    (h : Tendsto (fun A => B (-A)/A^((3:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 constant)) :
    (∀ γ < constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Active he A γ) ∧
    (∀ γ > constant, ∀ᶠ A in 𝓝[>] (0:ℝ), Inactive he A γ) := by
  constructor
  · intro γ hγ
    filter_upwards [hF,h.eventually (lt_mem_nhds hγ),self_mem_nhdsWithin] with A hf hb
      (hA : 0 < A)
    exact hf.active (slice γ A) ((lt_div_iff₀ (by positivity : 0 < A^((3:ℝ)/2))).mp hb)
  intro γ hγ
  filter_upwards [hF,h.eventually (gt_mem_nhds hγ),self_mem_nhdsWithin] with A hf hb (hA : 0 < A)
  exact hf.inactive (slice γ A) ((div_lt_iff₀ (by positivity : 0 < A^((3:ℝ)/2))).mp hb).le

end Rotor.Ninth
end
