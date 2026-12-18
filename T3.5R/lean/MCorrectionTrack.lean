import MCorrection
import WLeadDriftBranches

/-! Transfer of a fixed-peak drift to an actual analytic fold.
The expansion also controls the derivative with respect to strength. -/
open Filter Asymptotics
open scoped Topology
noncomputable section
namespace Rotor.Drift
open WLead

structure Expansion (A : WLead.Law) (b k : ℝ) (B Z R : ℝ → ℝ) : Prop where
  track : Track A b 1 B Z
  symmetry : ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η
  remainder : AnalyticAt ℝ R 0
  identity : ∀ᶠ η in 𝓝 (0:ℝ), B η = b + k * η^2 + η^4 * R η

variable {A : WLead.Law} {b k C : ℝ} {G : ℝ → ℝ → ℝ} {B Z R : ℝ → ℝ}

theorem expansion (h : Center A G b 1) (ht : Track A b 1 B Z)
    (he : ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η)
    (hl : Tendsto (fun η => surface A ((η,b),1)/η^2) (𝓝[≠] 0) (𝓝 (-C)))
    (hk : C / deriv (fun v => surface A ((0,v),1)) b = k) :
    ∃ R, Expansion A b k B Z R := by
  obtain ⟨_,hs,_,hd⟩ := h.at_zero
  obtain ⟨hb,hz,ha,hu,h₁,h₂,hz'⟩ := ht
  obtain ⟨R,hR,hj⟩ := Correction.shift h.regular hs hd hb hz ha hu he
    (hz'.mono fun _ h => h.1) hl
  rw [neg_neg,hk] at hj
  exact ⟨R,⟨hb,hz,ha,hu,h₁,h₂,hz'⟩,he,hR,hj⟩

theorem Expansion.bigO (h : Expansion A b k B Z R) :
    (fun η => B η - (b + k * η^2)) =O[𝓝 (0:ℝ)] (fun η => η^4) := by
  apply isBigO_iff.mpr
  refine ⟨|R 0|+1,?_⟩
  have hr := h.remainder.continuousAt.abs.eventually (eventually_lt_nhds
    (show |R 0| < |R 0|+1 by linarith))
  filter_upwards [h.identity,hr] with η he ht
  rw [he,add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

theorem Expansion.strength (h : Expansion A b k B Z R) :
    ∀ᶠ η in 𝓝 (0:ℝ), deriv B η = η * (2*k+η^2*(4*R η+η*deriv R η)) := by
  filter_upwards [h.identity.eventually_nhds,h.remainder.eventually_analyticAt] with η he hr
  have d := (((hasDerivAt_id' η).pow 2).const_mul k).const_add b
  have e := ((hasDerivAt_id' η).pow 4).mul hr.differentiableAt.hasDerivAt
  refine ((d.add e).congr_of_eventuallyEq (f₁ := B) he).deriv.trans ?_
  simp only [Pi.pow_apply]
  ring

theorem Expansion.negative (h : Expansion A b k B Z R) (hk : k < 0) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), deriv B η < 0 ∧ B η < b := by
  have hr := h.remainder.continuousAt
  have hd := h.remainder.deriv.continuousAt
  have h₁ : ContinuousAt (fun η => 2*k+η^2*(4*R η+η*deriv R η)) 0 := by fun_prop
  have h₂ : ContinuousAt (fun η => k+η^2*R η) 0 := by fun_prop
  have ha := h₁.eventually (eventually_lt_nhds (show 2*k+0^2*(4*R 0+0*deriv R 0) < 0
    by simpa using (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) hk)))
  have hb := h₂.eventually (eventually_lt_nhds (show k+0^2*R 0 < 0 by simpa using hk))
  filter_upwards [nhdsWithin_le_nhds ha,nhdsWithin_le_nhds hb,
    nhdsWithin_le_nhds h.strength,nhdsWithin_le_nhds h.identity,self_mem_nhdsWithin]
    with η ha' hb' hd' he (hη : 0 < η)
  rw [hd',he]
  refine ⟨mul_neg_of_pos_of_neg hη ha',?_⟩
  have hh := mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hb'
  linarith

end Rotor.Drift
end
